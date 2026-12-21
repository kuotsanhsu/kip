import Std.Http.Data.URI

/-! # `Std.Http.URI.Path.normalize` and `toDecodedSegments` do not commute

`Std.Http.URI.Path` holds its segments percent-encoded (`EncodedSegment`). `normalize` removes the
dot segments (RFC 3986 §5.2.4) by comparing them in that form with `.` and `..`, and its docstring
says it does no percent-encoding normalization. `toDecodedSegments` decodes afterwards. So
`%2E%2E`, which percent-encoding normalization (§6.2.2.2) makes `..`, gets past `normalize` and
comes out of `toDecodedSegments` as `..`; decoding first and normalizing after removes it.

A second mismatch has no order to fix: `toDecodedSegments` returns a segment that is not UTF-8 once
decoded in its encoded form, as if decoded, so `/%FF` and `/%25FF` decode alike. `EncodedSegment.decode`
returns `none` there.

## Consequences

A server that maps `normalize` then `toDecodedSegments` onto files serves `/a/%2E%2E/%2E%2E/x` from
outside its root. `%2F` is another way out, though no fault of the order: it decodes to `/` inside
one segment (§2.2: a reserved character and its encoding are not equivalent), which `FilePath`
splits again, and a segment such as `/etc/x` replaces the root, since `FilePath.join` returns an
absolute right side as is. Verso's `verso-serve` normalizes the decoded segments a second time and
refuses separators (`confineSegments` in `VersoServe/Static.lean`).

## The fix

`HTTP11.Path`: decode each segment (`EncodedSegment.decode`, failing on non-UTF-8), then remove the
dot segments of the decoded ones. Lean does not let an importer deprecate `normalize`
(`Cannot add attribute [deprecated] … because it is in an imported module`), so `HTTP11` takes no
`Std.Http.URI.Path` past `HTTP11.Path.ofURI?`.

The `#guard`s fail once `Std.Http` changes either behavior. -/

namespace Quirks.Http.NormalizeDecode

open Std.Http

private
def path (target : String) : URI.Path :=
  (RequestTarget.parse! target).pathOrRoot

/-- What `Std.Http` offers: normalize the encoded segments, then decode them. -/
def normalizeDecode (target : String) : Array String :=
  (path target).normalize.toDecodedSegments

/-- Decode the segments, then remove their dot segments (§5.2.4 without the final `/` rule). -/
def decodeNormalize (target : String) : Array String :=
  (path target).toDecodedSegments.foldl (init := #[]) fun out s =>
    if s = ".." then out.pop else if s = "." then out else out.push s

#guard normalizeDecode "/a/../b" == #["b"]
#guard decodeNormalize "/a/../b" == #["b"]

-- `%2E%2E` and `%2e%2e` survive `normalize` and decode to `..`.
#guard normalizeDecode "/a/%2E%2E/%2E%2E/x" == #["a", "..", "..", "x"]
#guard normalizeDecode "/a/%2e%2e/x" == #["a", "..", "x"]
#guard decodeNormalize "/a/%2E%2E/%2E%2E/x" == #["x"]

-- `%2F` puts `/` inside a segment, in either order.
#guard normalizeDecode "/..%2Fx" == #["../x"]
#guard decodeNormalize "/%2Fetc%2Fx" == #["/etc/x"]

-- A segment that is not UTF-8 once decoded comes back encoded, as if decoded.
#guard normalizeDecode "/%FF" == normalizeDecode "/%25FF"
#guard (path "/%FF").segments.map (·.decode) == #[none]
#guard (path "/%25FF").segments.map (·.decode) == #[some "%FF"]

end Quirks.Http.NormalizeDecode
