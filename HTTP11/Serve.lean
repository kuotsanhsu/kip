import Std.Http.Server
import HTTP11.Path

/-! # `serve`

Serves the files under a directory on 127.0.0.1:

  serve [DIR [PORT]]

`DIR` defaults to the current directory and `PORT` to 8080. A directory answers with its
`index.html`, after a redirect that adds the final `/` its relative links need. `C17/ISO/Makefile`
runs it on `.lake/build/html`, where pages sit at the paths of their modules (`make serve`). -/

namespace HTTP11.Serve

structure StaticDir where
  root : System.FilePath

private
def contentTypeFor (path : System.FilePath) : String :=
  match path.extension with
  | some "html" => "text/html; charset=utf-8"
  | some "css" => "text/css; charset=utf-8"
  | some "js" => "text/javascript; charset=utf-8"
  | some "json" => "application/json"
  | some "pdf" => "application/pdf"
  | _ => "application/octet-stream"

/-- The file under `root` that a normalized path names, or `none` if a segment holds `/` (sent as
`%2F`) or NUL, which no file name does. With no dot segment left, nothing else can leave `root`.
Empty segments, from `//` or a final `/`, name nothing. -/
private
def resolve (root : System.FilePath) (p : Path.Normal) : Option System.FilePath :=
  if p.segments.any fun s => s.val.contains '/' || s.val.contains '\x00' then none
  else some $ p.segments.foldl (fun fp s => if s.val.isEmpty then fp else fp / s.val) root

open Std.Http (Response) in
instance : Std.Http.Server.Handler StaticDir where
  onRequest self req := do
    let uri := req.line.uri.pathOrRoot
    let some p := Path.ofURI? uri
      | Response.badRequest |>.text "Bad Request"
    let p := p.normalize
    let some fp := resolve self.root p
      | Response.forbidden |>.text "Forbidden"
    let isDir ← fp.isDir
    if isDir && !p.segments.back?.all (·.val.isEmpty) then
      return ← Response.withStatus .movedPermanently |>.header! "Location" s!"{uri}/" |>.text ""
    let fp := if isDir then fp / "index.html" else fp
    if ← fp.pathExists then
      Response.ok |>.header! "Content-Type" (contentTypeFor fp) |>.bytes (← IO.FS.readBinFile fp)
    else
      Response.notFound |>.text "Not Found"
  onFailure _ e := IO.eprintln s!"serve: {e}"

def serveDir (root : System.FilePath) (addr : Std.Net.SocketAddress) : Std.Async.Async Unit := do
  let server ← Std.Http.Server.serve addr (StaticDir.mk root)
  server.waitShutdown

def localhost : Std.Net.IPv4Addr := .ofParts 127 0 0 1

private
def parseArgs : List String → Option (System.FilePath × UInt16)
  | [] => some (".", 8080)
  | [dir] => some (dir, 8080)
  | [dir, port] => port.toNat? >>= fun n => if n < UInt16.size then some (dir, n.toUInt16) else none
  | _ => none

end HTTP11.Serve

open HTTP11.Serve in
def main (args : List String) : IO UInt32 := do
  let some (dir, port) := parseArgs args
    | IO.eprintln "usage: serve [DIR [PORT]]" *> pure 2
  let root ← IO.FS.realPath dir
  unless ← root.isDir do
    IO.eprintln s!"serve: {dir} is not a directory"
    return 2
  IO.eprintln s!"serve: {root} at http://127.0.0.1:{port}/"
  Std.Async.Async.block $ serveDir root $ .v4 { addr := localhost, port }
  return 0
