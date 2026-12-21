import Std.Http.Data.URI

/-! # Request paths, decoded

RFC 3986 §2.4: a URI is split into its components, and a path into its segments, before the
percent-encoded octets in them are decoded; decoding first would take an encoded delimiter for a
real one. `Path` holds the segments of a path, each decoded, and is the certificate that this
happened: `ofURI?` is its only constructor. A segment can hold `/`, sent as `%2F` (§2.2: a reserved
character and its encoding are not equivalent), so a path is no single decoded `String`.

`normalize` removes the dot segments (§5.2.4) of the decoded segments. A decoded segment is `.` or
`..` exactly when its percent-encoding normalization (§6.2.2.2) is, since `.` is unreserved and
`%2E` is its only encoding; so `%2E%2E` is `..`. `Std.Http.URI.Path.normalize` compares the segments
still encoded and keeps `%2E%2E` (see `Quirks.Http.NormalizeDecode`). Lean does not let an importer
deprecate it, so nothing here takes a `Std.Http.URI.Path` past `ofURI?`. -/

namespace HTTP11

/-- The segments of an absolute path, each percent-decoded. -/
structure Path where
  private mk ::
  segments : Array String
deriving BEq, Repr

/-- A segment of a normalized path: no dot segment. -/
abbrev Name := {s : String // s ≠ "." ∧ s ≠ ".."}

/-- A path without dot segments. -/
structure Path.Normal where
  segments : Array Name

namespace Path

/-- Decodes each segment of `p`, or `none` if one is not UTF-8 once decoded.
`Std.Http.URI.Path.toDecodedSegments` keeps such a segment encoded instead, which makes `/%FF` and
`/%25FF` the same path. -/
def ofURI? (p : Std.Http.URI.Path) : Option Path :=
  mk <$> p.segments.mapM (·.decode)

/-- Removes the dot segments (RFC 3986 §5.2.4): `.` goes, and `..` takes the segment before it, or
nothing at the root. A final dot segment leaves an empty one, so that the path still ends in `/`:
`/a/b/..` is `/a/`. -/
def normalize (p : Path) : Normal :=
  let out := p.segments.foldl (init := #[]) fun out s =>
    if h₁ : s = ".." then out.pop else if h₂ : s = "." then out else out.push ⟨s, h₂, h₁⟩
  ⟨if p.segments.back?.any (fun s => s == "." || s == "..") then out.push ⟨"", by decide⟩ else out⟩

end Path

end HTTP11
