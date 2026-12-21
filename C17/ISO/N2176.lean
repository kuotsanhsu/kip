import Lean.Data.Json

open Lean

/-!
# N2176Lean — Pure stdin→stdout filter: MuPDF `stext.json` → minimal semantic HTML5

Usage (`make html` in this directory runs the first, into `.lake/build/html/C17/ISO/index.html`):
  mutool draw -F stext.json N2176.pdf "28-149,353-356" | lake -d ../.. exe N2176 > index.html
  lake -d ../.. exe N2176 --no-style < N2176.stext.json > raw.html
-/

/-! ## 1. Data model -/

structure Span where
  x : Int
  y : Int
  w : Int
  h : Int
  size : Int
  isMono : Bool
  isBold : Bool
  isItalic : Bool
  text : String
deriving Inhabited

structure Row where
  pageIdx : Nat
  bodyX : Int
  pnum : Option String
  x0 : Int
  y0 : Int
  y1 : Int
  spans : Array Span
deriving Inhabited

/-! ## 2. Modular HTML Coding Style (toggleable as a single unit) -/

namespace HtmlStyle

structure Config where
  /-- Toggle all `readme.html`-style formatting rules on or off together. -/
  enabled : Bool := true
deriving Inhabited

private def isAbbrevEnd (acc : String) : Bool :=
  let abbrevs := #["e.g.", "i.e.", "etc.", "vs.", "al.", "No.", "Fig.", "Sec.", "p.", "pp."]
  abbrevs.any fun a => acc.endsWith a

/-- Break prose into one sentence per line, ignoring periods inside tags, `<code>`, `<a>`, `<sup>`,
    and common abbreviations. Never called on `<pre>` content. -/
def splitSentences (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let n := chars.size
  let mut out := ""
  let mut inTag := false
  let mut tagName := ""
  let mut readingTagName := false
  let mut isCloseTag := false
  let mut codeDepth : Nat := 0
  let mut aDepth : Nat := 0
  let mut supDepth : Nat := 0
  let mut i : Nat := 0
  while i < n do
    let c := chars[i]!
    if c == '<' then
      inTag := true
      tagName := ""
      readingTagName := true
      isCloseTag := (i + 1 < n && chars[i + 1]! == '/')
      out := out.push c
      i := i + 1
    else if inTag then
      if c == '>' then
        inTag := false
        let tn := tagName.toLower
        if tn == "code" then
          codeDepth := if isCloseTag then codeDepth - 1 else codeDepth + 1
        else if tn == "a" then
          aDepth := if isCloseTag then aDepth - 1 else aDepth + 1
        else if tn == "sup" then
          supDepth := if isCloseTag then supDepth - 1 else supDepth + 1
        out := out.push c
      else
        if readingTagName then
          if c == '/' && tagName.isEmpty then pure ()
          else if c.isAlphanum then tagName := tagName.push c
          else readingTagName := false
        out := out.push c
      i := i + 1
    else
      out := out.push c
      let protected_ := codeDepth > 0 || aDepth > 0 || supDepth > 0
      if !protected_ && (c == '.' || c == '?' || c == '!') then
        -- Allow optional closing `)` / `"` / `”` / `<sup>...</sup>` immediately after punctuation,
        -- then check for space + uppercase/opening-tag start of next sentence.
        if i + 2 < n && chars[i + 1]! == ' ' then
          let next := chars[i + 2]!
          let startsNext := next.isUpper || next == '<' || next == '(' || next == '“'
          if startsNext && !(c == '.' && isAbbrevEnd out) then
            out := out.push '\n'
            i := i + 2 -- consume the space
            continue
      i := i + 1
  return out

def sectionBreak (cfg : Config) (level : Nat) : String :=
  if !cfg.enabled then ""
  else if level <= 2 then "\n\n"
  else "\n"

def formatProse (cfg : Config) (html : String) : String :=
  if cfg.enabled then splitSentences html else html

/-- Format `<pre><code>` using `readme.html`'s angle-bracket break style (`<pre><code\n>...`)
    so no extraneous newline is injected into rendered `<pre>` content. -/
def formatPreCode (cfg : Config) (codeLines : Array String) : String :=
  let body := String.intercalate "\n" codeLines.toList
  if cfg.enabled then
    s!"<pre><code\n>{body}</code\n></pre>\n"
  else
    s!"<pre><code>{body}</code></pre>\n"

def formatList (cfg : Config) (tag : String) (items : Array String) : String :=
  let rendered := items.map fun it =>
    let body := if cfg.enabled then splitSentences it else it
    if cfg.enabled then s!"  <li>{body}</li>" else s!"<li>{body}</li>"
  s!"<{tag}>\n" ++ String.intercalate "\n" rendered.toList ++ s!"\n</{tag}>\n"

def formatGrammar (cfg : Config) (attrs : String) (entries : Array (Bool × String)) : String :=
  let indent := if cfg.enabled then "  " else ""
  let lines := entries.map fun (isDt, body) =>
    if isDt then s!"{indent}<dt>{body}</dt>" else s!"{indent}<dd>{body}</dd>"
  s!"<dl class=\"grammar\"{attrs}>\n" ++ String.intercalate "\n" lines.toList ++ "\n</dl>\n"

end HtmlStyle

/-! ## 3. JSON extraction & geometry inference (no PDF path or page numbers needed) -/

private def getIntField (j : Json) (k : String) (d : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => n.mantissa / (10 ^ n.exponent)
  | _ => d

private def getStrField (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def htmlEscape (s : String) (monoNorm : Bool := false) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    match c with
    | '&' => out := out ++ "&amp;"
    | '<' => out := out ++ "&lt;"
    | '>' => out := out ++ "&gt;"
    | '\u2019' => out := out.push (if monoNorm then '\'' else c)
    | '\u2018' => out := out.push (if monoNorm then '`' else c)
    | _ => out := out.push c
  return out

private def isAllDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

private def parseFnTag (s : String) : Option Nat :=
  let t := s.trimAscii.toString
  if t.endsWith ")" then
    let numStr := (t.dropEnd 1).toString
    if isAllDigits numStr then numStr.toNat? else none
  else none

/-- Infer a page's left body margin directly from its own span x-coordinates. -/
private def inferBodyX (spans : Array Span) : Int := Id.run do
  let mut counts : Array (Int × Nat) := #[]
  for sp in spans do
    if sp.x >= 70 && sp.x <= 95 && sp.size >= 8 && sp.w >= 40 then
      let mut found := false
      for i in [:counts.size] do
        let (x, c) := counts[i]!
        if (x - sp.x).natAbs <= 1 then
          counts := counts.set! i (x, c + 1)
          found := true
          break
      if !found then
        counts := counts.push (sp.x, 1)
  if counts.isEmpty then return 86
  let best := counts.foldl (fun acc p => if p.2 > acc.2 then p else acc) counts[0]!
  return best.1

private def extractPageSpans (pageJson : Json) : Array Span := Id.run do
  let mut spans : Array Span := #[]
  match pageJson.getObjVal? "blocks" with
  | .ok (.arr blocks) =>
    for b in blocks do
      if getStrField b "type" != "text" then continue
      match b.getObjVal? "lines" with
      | .ok (.arr lines) =>
        for l in lines do
          let bbox := (l.getObjVal? "bbox").toOption.getD Json.null
          let font := (l.getObjVal? "font").toOption.getD Json.null
          let x := getIntField bbox "x"
          let y := getIntField bbox "y"
          let w := getIntField bbox "w"
          let h := getIntField bbox "h"
          if y < 62 || y > 768 then continue
          let fam := getStrField font "family"
          let wt := getStrField font "weight"
          let st := getStrField font "style"
          let sz := getIntField font "size" 10
          let txt := getStrField l "text"
          if !txt.trimAscii.isEmpty then
            spans := spans.push {
              x, y, w, h, size := sz,
              isMono := fam == "monospace",
              isBold := wt == "bold",
              isItalic := st == "italic",
              text := txt
            }
      | _ => pure ()
  | _ => pure ()
  return spans

private def renderSpan (sp : Span) (lineMainSize : Int) (inGrammar : Bool := false) : String :=
  let core := sp.text.trimAscii.toString
  if core.isEmpty then sp.text
  else
    let lead := if sp.text.startsWith " " then " " else ""
    let trail := if sp.text.endsWith " " then " " else ""
    match parseFnTag core with
    | some fnNum =>
      if sp.size <= lineMainSize - 2 && !sp.isMono then
        s!"{lead}<sup><a href=\"#fn{fnNum}\">{fnNum})</a></sup>{trail}"
      else
        s!"{lead}{htmlEscape core}{trail}"
    | none =>
      if core == "opt" && sp.size <= lineMainSize - 2 && !sp.isMono then
        s!"{lead}<sub>opt</sub>{trail}"
      else if sp.isMono then
        let e := htmlEscape core true
        if sp.isBold then s!"{lead}<code><b>{e}</b></code>{trail}"
        else if sp.isItalic then s!"{lead}<code><i>{e}</i></code>{trail}"
        else s!"{lead}<code>{e}</code>{trail}"
      else
        let e := htmlEscape core false
        if sp.isBold && sp.isItalic then s!"{lead}<b><i>{e}</i></b>{trail}"
        else if sp.isBold then s!"{lead}<b>{e}</b>{trail}"
        else if sp.isItalic then
          let tag := if inGrammar then "var" else "i"
          s!"{lead}<{tag}>{e}</{tag}>{trail}"
        else s!"{lead}{e}{trail}"

private def rowText (r : Row) : String := Id.run do
  let mut out := ""
  let mut prevEnd : Option Int := none
  for s in r.spans do
    if let some pe := prevEnd then
      if s.x - pe > 2 && !out.endsWith " " && !s.text.startsWith " " then
        out := out.push ' '
    out := out ++ s.text
    prevEnd := some (s.x + s.w)
  return out

private def isMonoRow (r : Row) : Bool := Id.run do
  let mut mc := 0
  let mut tc := 0
  for s in r.spans do
    let l := s.text.trimAscii.toString.length
    tc := tc + l
    if s.isMono then mc := mc + l
  return tc > 0 && mc * 5 >= tc * 3

private def rubricNames : Array String :=
  #["Syntax", "Constraints", "Semantics", "Description", "Returns",
    "Environmental limits", "Recommended practice", "Runtime-constraints"]

private def isHeadingRow (r : Row) : Option (Nat × String × String) := Id.run do
  let txt := (rowText r).trimAscii.toString
  if txt.isEmpty then return none
  let mut boldC := 0
  let mut totC := 0
  let mut maxSz : Int := 0
  for s in r.spans do
    let l := s.text.trimAscii.toString.length
    totC := totC + l
    if s.isBold then boldC := boldC + l
    if s.size > maxSz then maxSz := s.size
  if totC == 0 || boldC * 5 < totC * 4 || maxSz < 9 then return none
  if txt == "Annex A" && maxSz >= 13 then
    return some (2, "A", "Annex A")
  let parts := txt.splitOn " "
  match parts with
  | tok :: rest =>
    if rest.isEmpty then return none
    if tok.endsWith "." && maxSz >= 13 then
      let id := (tok.dropEnd 1).toString
      if isAllDigits id then return some (2, id, txt)
    let segs := tok.splitOn "."
    if segs.length >= 2 then
      let okHead := segs.head! == "A" || isAllDigits segs.head!
      let okTail := segs.tail!.all isAllDigits
      if okHead && okTail && (r.x0 - r.bodyX) <= 4 && (maxSz >= 11 || segs.length >= 4) then
        let lvl := min 6 (segs.length + 1)
        return some (lvl, tok, txt)
    return none
  | [] => return none

private def isGrammarLhs (r : Row) : Bool :=
  let txt := (rowText r).trimAscii.toString
  let hasItal := r.spans.any (·.isItalic)
  if txt.startsWith "(" && txt.contains ':' && hasItal then true
  else if (r.x0 - r.bodyX) < 55 && hasItal && (txt.endsWith ":" || txt.endsWith ": one of") then true
  else false

private def groupPage (pageIdx : Nat) (spans : Array Span) : Array Row × Array (Nat × Array Span) := Id.run do
  let bx := inferBodyX spans
  let sorted := spans.qsort fun a b => if a.y != b.y then a.y < b.y else a.x < b.x
  let mut fnIdx : Option Nat := none
  for i in [:sorted.size] do
    let sp := sorted[i]!
    if sp.y > 450 && sp.size <= 6 && (parseFnTag sp.text).isSome then
      fnIdx := some i
      break
  let (mainSpans, fnSpans) := match fnIdx with
    | some idx => (sorted.extract 0 idx, sorted.extract idx sorted.size)
    | none => (sorted, #[])

  -- Group main spans into visual rows
  let mut rows : Array Row := #[]
  let mut cur : Array Span := #[]
  let mut curY : Int := -1000
  let flush (acc : Array Row) (grp : Array Span) : Array Row :=
    if grp.isEmpty then acc
    else
      let g := grp.qsort fun a b => a.x < b.x
      let f := g[0]!
      let (pnum, rest) :=
        if f.x < bx - 8 && f.size <= 8 && isAllDigits f.text.trimAscii.toString then
          (some f.text.trimAscii.toString, g.extract 1 g.size)
        else (none, g)
      if rest.isEmpty then acc
      else
        let r0 := rest[0]!
        let maxY1 := rest.foldl (fun m s => max m (s.y + s.h)) (r0.y + r0.h)
        acc.push { pageIdx, bodyX := bx, pnum, x0 := r0.x, y0 := r0.y, y1 := maxY1, spans := rest }
  for sp in mainSpans do
    if !cur.isEmpty && (sp.y - curY) > 4 then
      rows := flush rows cur
      cur := #[sp]
      curY := sp.y
    else
      if cur.isEmpty then curY := sp.y
      cur := cur.push sp
  rows := flush rows cur

  -- Group footnote spans by footnote number
  let mut fns : Array (Nat × Array Span) := #[]
  for sp in fnSpans do
    if sp.size <= 6 then
      match parseFnTag sp.text with
      | some n => fns := fns.push (n, #[])
      | none =>
        if !fns.isEmpty then
          let (n, arr) := fns.back!
          fns := fns.pop.push (n, arr.push sp)
    else if !fns.isEmpty then
      let (n, arr) := fns.back!
      fns := fns.pop.push (n, arr.push sp)

  return (rows, fns)

private def isOrderedItemStart (txt : String) : Option String :=
  match txt.splitOn "." with
  | n :: rest =>
    if !rest.isEmpty && isAllDigits n then
      let after := String.intercalate "." rest
      if after.startsWith " " then some after.trimAsciiStart.toString else none
    else none
  | [] => none

private def stripBullet (txt : String) : Option String :=
  if txt.startsWith "—" then some ((txt.drop 1).toString.trimAsciiStart.toString)
  else if txt.startsWith "–" then some ((txt.drop 1).toString.trimAsciiStart.toString)
  else none

private def renderRowInline (r : Row) (inGrammar : Bool := false) : String := Id.run do
  let lineSz := r.spans.foldl (fun m s => max m s.size) 9
  let mut out := ""
  let mut prevEnd : Option Int := none
  for s in r.spans do
    let rendered := renderSpan s lineSz inGrammar
    if let some pe := prevEnd then
      if s.x - pe > 2 && !out.endsWith " " && !rendered.startsWith " " then
        out := out.push ' '
    out := out ++ rendered
    prevEnd := some (s.x + s.w)
  return out

/-! ## 4. Main stdin→stdout converter -/

def convertJson (json : Json) (styleCfg : HtmlStyle.Config) : Except String String := do
  let pagesArr ← match json.getObjVal? "pages" with
    | .ok (.arr arr) => pure arr
    | _ => throw "missing 'pages' array in stext.json"

  let mut allRows : Array Row := #[]
  let mut allFns : Array (Nat × Array Span) := #[]
  for i in [:pagesArr.size] do
    let sp := extractPageSpans pagesArr[i]!
    let (rows, fns) := groupPage i sp
    allRows := allRows ++ rows
    allFns := allFns ++ fns

  let mut out :=
    "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n" ++
    "<meta charset=\"utf-8\"/>\n" ++
    "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\"/>\n" ++
    "<title>ISO/IEC 9899:2017 (N2176)</title>\n" ++
    "<link rel=\"stylesheet\" href=\"n2176.css\"/>\n" ++
    "<script type=\"module\" src=\"doc_toc.js\"></script>\n" ++
    "</head>\n<body>\n" ++
    "<doc-toc for=\"content\"></doc-toc>\n\n" ++
    "<main id=\"content\">\n"

  let mut openLevels : Array Nat := #[]
  let mut curSec := "doc"
  let mut inSyntax := false
  let n := allRows.size
  let mut i : Nat := 0

  while i < n do
    let r := allRows[i]!
    let txt := (rowText r).trimAscii.toString
    let relX := r.x0 - r.bodyX

    if txt.startsWith "A.2 Phrase structure grammar" then break

    -- 1. Headings
    match isHeadingRow r with
    | some (lvl, sid, title) =>
      let mut titleHtml := htmlEscape title
      if sid == "A" && i + 2 < n && (rowText allRows[i + 1]!).contains "(informative)" then
        let sub := (rowText allRows[i + 2]!).trimAscii.toString
        titleHtml := s!"Annex A (informative) &mdash; {htmlEscape sub}"
        i := i + 2
      while !openLevels.isEmpty && openLevels.back! >= lvl do
        openLevels := openLevels.pop
        out := out ++ "</section>\n"
      out := out ++ HtmlStyle.sectionBreak styleCfg lvl
      out := out ++ s!"<section id=\"{sid}\">\n<h{lvl}>{titleHtml}</h{lvl}>\n"
      openLevels := openLevels.push lvl
      curSec := sid
      inSyntax := sid.startsWith "A.1"
      i := i + 1
      continue
    | none => pure ()

    -- 2. Sub-rubrics (Syntax, Constraints, Semantics, ...)
    if r.pnum.isNone && rubricNames.contains txt && relX <= 4 && r.spans[0]!.isBold then
      out := out ++ s!"<p class=\"rubric\"><b>{htmlEscape txt}</b></p>\n"
      inSyntax := (txt == "Syntax")
      i := i + 1
      continue

    -- 3. Grammar block
    if inSyntax && isGrammarLhs r then
      let attrs := match r.pnum with
        | some pn => s!" id=\"{curSec}p{pn}\" data-p=\"{pn}\""
        | none => ""
      let mut entries : Array (Bool × String) := #[]
      let mut first := true
      while i < n do
        let gr := allRows[i]!
        let gtxt := (rowText gr).trimAscii.toString
        if (!first && gr.pnum.isSome) || (isHeadingRow gr).isSome || rubricNames.contains gtxt then break
        if gtxt.startsWith "Forward references:" then break
        first := false
        if isGrammarLhs gr then
          entries := entries.push (true, (renderRowInline gr true).trimAscii.toString)
          i := i + 1
        else if (gr.x0 - gr.bodyX) >= 20 then
          entries := entries.push (false, (renderRowInline gr true).trimAscii.toString)
          i := i + 1
        else break
      out := out ++ HtmlStyle.formatGrammar styleCfg attrs entries
      continue

    -- 4. Code block
    if r.pnum.isNone && relX >= 22 && isMonoRow r then
      let baseX := r.x0
      let mut codeLines : Array String := #[]
      while i < n do
        let cr := allRows[i]!
        if cr.pnum.isSome || (isHeadingRow cr).isSome then break
        if (cr.x0 - cr.bodyX) < 20 || !isMonoRow cr then break
        let ind := ((cr.x0 - baseX) / 5).toNat
        let raw := (renderRowInline cr false).replace "<code>" "" |>.replace "</code>" ""
        codeLines := codeLines.push (String.ofList (List.replicate ind ' ') ++ raw.trimAscii.toString)
        i := i + 1
      out := out ++ HtmlStyle.formatPreCode styleCfg codeLines
      continue

    -- 5. Unordered bullet list (— ...)
    if r.pnum.isNone && relX >= 5 && (stripBullet txt).isSome then
      let mut items : Array String := #[]
      while i < n do
        let br := allRows[i]!
        let btxt := (rowText br).trimAscii.toString
        if br.pnum.isSome || (isHeadingRow br).isSome || rubricNames.contains btxt then break
        if (br.x0 - br.bodyX) < 5 || (stripBullet btxt).isNone then break
        let mut itemBuf := (renderRowInline br false).trimAscii.toString
        if itemBuf.startsWith "—" || itemBuf.startsWith "–" then
          itemBuf := (itemBuf.drop 1).toString.trimAsciiStart.toString
        let mut prev := br
        i := i + 1
        while i < n do
          let cr := allRows[i]!
          let ctxt := (rowText cr).trimAscii.toString
          if cr.pnum.isSome || (isHeadingRow cr).isSome || rubricNames.contains ctxt then break
          if (cr.x0 - cr.bodyX) >= 5 && (stripBullet ctxt).isSome then break
          if (cr.x0 - cr.bodyX) < 8 then break
          if cr.pageIdx == prev.pageIdx && (cr.y0 - prev.y1) > 7 then break
          itemBuf := itemBuf ++ " " ++ (renderRowInline cr false).trimAscii.toString
          prev := cr
          i := i + 1
        items := items.push itemBuf
      out := out ++ HtmlStyle.formatList styleCfg "ul" items
      continue

    -- 6. Ordered sub-list (1. / 2. ...)
    if r.pnum.isNone && relX >= 5 && (isOrderedItemStart txt).isSome then
      let mut items : Array String := #[]
      while i < n do
        let or_ := allRows[i]!
        let otxt := (rowText or_).trimAscii.toString
        if or_.pnum.isSome || (isHeadingRow or_).isSome || rubricNames.contains otxt then break
        if (or_.x0 - or_.bodyX) < 5 || (isOrderedItemStart otxt).isNone then break
        let rawLine := (renderRowInline or_ false).trimAscii.toString
        let mut itemBuf := match rawLine.splitOn ". " with
          | _ :: rest => String.intercalate ". " rest
          | [] => rawLine
        let mut prev := or_
        i := i + 1
        while i < n do
          let cr := allRows[i]!
          let ctxt := (rowText cr).trimAscii.toString
          if cr.pnum.isSome || (isHeadingRow cr).isSome || rubricNames.contains ctxt then break
          if (cr.x0 - cr.bodyX) >= 5 && (isOrderedItemStart ctxt).isSome then break
          if (cr.x0 - cr.bodyX) < 8 then break
          if cr.pageIdx == prev.pageIdx && (cr.y0 - prev.y1) > 7 then break
          itemBuf := itemBuf ++ " " ++ (renderRowInline cr false).trimAscii.toString
          prev := cr
          i := i + 1
        items := items.push itemBuf
      out := out ++ HtmlStyle.formatList styleCfg "ol" items
      continue

    -- 7. Regular paragraph (prose / note / example / forward-refs)
    let isExample := txt.startsWith "EXAMPLE" && r.spans[0]!.isBold && r.spans[0]!.size <= 8
    let isNote := txt.startsWith "NOTE" && r.spans[0]!.isBold && r.spans[0]!.size <= 8
    let isFwd := txt.startsWith "Forward references:" && r.spans[0]!.isBold
    let mut pBuf := (renderRowInline r false).trimAscii.toString
    let mut prev := r
    i := i + 1
    while i < n do
      let nr := allRows[i]!
      let ntxt := (rowText nr).trimAscii.toString
      let nrelX := nr.x0 - nr.bodyX
      if nr.pnum.isSome || (isHeadingRow nr).isSome || rubricNames.contains ntxt then break
      if ntxt.startsWith "Forward references:" then break
      if nrelX >= 22 && isMonoRow nr then break
      if nrelX >= 5 && ((stripBullet ntxt).isSome || (isOrderedItemStart ntxt).isSome) then break
      if inSyntax && isGrammarLhs nr then break
      if nr.pageIdx == prev.pageIdx && (nr.y0 - prev.y1) > 7 then break
      pBuf := pBuf ++ " " ++ (renderRowInline nr false).trimAscii.toString
      prev := nr
      i := i + 1

    let mut attrs := ""
    match r.pnum with
    | some pn => attrs := attrs ++ s!" id=\"{curSec}p{pn}\" data-p=\"{pn}\""
    | none => pure ()
    if isExample then attrs := attrs ++ " class=\"example\""
    else if isNote then attrs := attrs ++ " class=\"note\""
    else if isFwd then attrs := attrs ++ " class=\"forward-refs\""

    let body := HtmlStyle.formatProse styleCfg pBuf
    out := out ++ s!"<p{attrs}>{body}</p>\n"

  while !openLevels.isEmpty do
    openLevels := openLevels.pop
    out := out ++ "</section>\n"

  if !allFns.isEmpty then
    out := out ++ HtmlStyle.sectionBreak styleCfg 2
    out := out ++ "<section id=\"footnotes\">\n<h2>Footnotes</h2>\n<ol class=\"footnotes\">\n"
    let sortedFns := allFns.qsort fun a b => a.1 < b.1
    for (fnNum, spans) in sortedFns do
      let raw := String.join (spans.toList.map fun s => renderSpan s 8 false)
      let body := HtmlStyle.formatProse styleCfg raw.trimAscii.toString
      let indent := if styleCfg.enabled then "  " else ""
      out := out ++ s!"{indent}<li id=\"fn{fnNum}\" value=\"{fnNum}\">{body}</li>\n"
    out := out ++ "</ol>\n</section>\n"

  out := out ++ "\n</main>\n</body>\n</html>\n"
  return out

def main (args : List String) : IO Unit := do
  let styleCfg : HtmlStyle.Config := { enabled := !args.contains "--no-style" }
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let json ← IO.ofExcept (Json.parse input)
  let html ← IO.ofExcept (convertJson json styleCfg)
  IO.print html
