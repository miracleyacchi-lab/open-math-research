import Lean.CoreM
import Lean.Replay
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for arg in args do
    let file ← findOLean arg.toName
    let data ← readModuleDataParts #[file]
    for (m,_) in data do
      for name in m.constNames, ci in m.constants do
        if ci.isUnsafe || ci.isPartial then
          IO.println s!"{arg} {name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
