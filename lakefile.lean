import Lake
open Lake DSL System

package c17

@[default_target]
lean_lib C17 where
  globs := #[.submodules `C17]

/-- Scan C sources: `c17scan [--dump] [--model] FILE...` -/
@[default_target]
lean_exe c17scan where
  root := `Main
