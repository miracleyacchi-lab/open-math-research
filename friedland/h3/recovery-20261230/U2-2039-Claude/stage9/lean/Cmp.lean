import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := [`RectangularH3.V24Central.incoming, `RectangularH3.V24Central.sendTo,
    `RectangularH3.V24Central.Piece.main, `RectangularH3.V24Central.Piece.tail, `RectangularH3.V24Central.Piece.which]
  let out ← IO.FS.Handle.mk args[1]! .write
  for f in (← IO.FS.lines args[0]!) do
    let (m, _) ← readModuleData f
    for ci in m.constants do
      if names.contains ci.name then
        out.putStrLn s!"## {ci.name} @ {f}\n  type: {ci.type}\n  value: {(ci.value?.map toString).getD "-"}"
