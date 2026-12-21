import Std.Http.Server

/-! # `serve`

Serves the files under a directory on 127.0.0.1, for the page that `N2176` makes:

  serve [DIR [PORT]]

`DIR` defaults to the current directory and `PORT` to 8080. A directory answers with its
`index.html`. `C17/Spec/ISO/Makefile` runs it on that directory (`make serve`). -/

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

/-- The path under `root` that the decoded segments of a normalized request path name, or `none`
for one that could leave `root`. `URI.Path.normalize` removes only the dot segments sent as such, so
`%2E%2E` still decodes to `..` and `%2F` to a `/` inside a segment. Empty segments, from `//` or a
trailing `/`, name nothing. -/
private
def resolve (root : System.FilePath) (segments : Array String) : Option System.FilePath :=
  if segments.any fun s => s == ".." || s.contains '/' then none
  else some $ segments.foldl (fun p s => if s.isEmpty then p else p / s) root

open Std.Http (Response) in
instance : Std.Http.Server.Handler StaticDir where
  onRequest self req := do
    let some fp := resolve self.root req.line.uri.pathOrRoot.normalize.toDecodedSegments
      | Response.forbidden |>.text "Forbidden"
    let fp := if ← fp.isDir then fp / "index.html" else fp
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
