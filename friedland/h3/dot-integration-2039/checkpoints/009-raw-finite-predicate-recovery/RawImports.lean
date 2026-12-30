import Lean.Environment
open Lean
public unsafe def main (args : List String) : IO Unit := do
 for file in args do
  let (md, reg) ← readModuleData ⟨file⟩
  let _keep := [reg]
  IO.println s!"{file} ({md.constants.size}): {md.imports.map (·.module)}"
