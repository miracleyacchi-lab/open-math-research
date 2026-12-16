import LeanChecker

/-!
Offline post-build check only. Run under the pinned Lean 4.33.1 binary,
with the source directories on LEAN_PATH and a newline-delimited module
list in NARROW_REPLAY_LIST. No declarations from this file are imported
by any proof. Replay uses the toolchain's original LeanChecker function.
-/
open Lean
#eval show IO Unit from do
  let some f ← IO.getEnv "NARROW_REPLAY_LIST" | throw <| IO.userError "missing module roster"
  let text ← IO.FS.readFile f
  for s in text.splitOn "\n" do
    unless s.isEmpty do
      let mod := s.toName
      if mod.isAnonymous then throw <| IO.userError "bad module name"
      IO.println s!"begin {mod}"
      replayFromImports mod
      IO.println s!"checked {mod}"
