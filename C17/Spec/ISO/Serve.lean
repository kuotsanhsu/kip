import Std.Http.Server

structure StaticDir where
  root : System.FilePath

private
def contentTypeFor (path : String) : String :=
  if path.endsWith ".html" then "text/html; charset=utf-8"
  else if path.endsWith ".css" then "text/css; charset=utf-8"
  else if path.endsWith ".js" then "text/javascript; charset=utf-8"
  else "application/octet-stream"

open Std.Http (Response) in
instance : Std.Http.Server.Handler StaticDir where
  onRequest self req := do
    let pathSegments := req.line.uri.pathOrRoot.normalize.toDecodedSegments
    let rel := if pathSegments.isEmpty then #["index.html"] else pathSegments
    if rel[0]! == ".." then
      Response.forbidden |>.text "Forbidden"
    else
      let fp := self.root / System.mkFilePath rel.toList
      if ← fp.pathExists then
        Response.ok |>.header! "Content-Type" (contentTypeFor rel.back!) |>.bytes (← IO.FS.readBinFile fp)
      else
        Response.notFound |>.text "Not Found"

def serveDir (root : System.FilePath) (addr : Std.Net.SocketAddress) : Std.Async.Async Unit := do
  let server ← Std.Http.Server.serve addr (StaticDir.mk root)
  server.waitShutdown

def localhost : Std.Net.IPv4Addr := .ofParts 127 0 0 1

def main (_ : List String) : IO Unit := do
  let root : System.FilePath ← IO.currentDir
  let addr : Std.Net.SocketAddress := .v4 {addr := localhost, port := 8080}
  Std.Async.Async.block <| serveDir root addr
