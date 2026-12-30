import Lean.Environment
open Lean
/-- Read serialized import entries only; never import the target module. -/
def main (args : List String) : IO Unit := do
  for p in args do
    let (m, _) ← readModuleData (System.FilePath.mk p)
    let imports := m.imports.toList.map fun i => i.module.toString
    IO.println (p ++ "\t" ++ String.intercalate "," imports)
