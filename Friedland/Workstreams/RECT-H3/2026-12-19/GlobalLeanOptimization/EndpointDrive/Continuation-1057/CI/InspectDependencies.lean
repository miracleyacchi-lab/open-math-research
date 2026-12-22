import Lean
open Lean

/-- Read the import metadata without loading a research environment. -/
def main (args : List String) : IO Unit := do
  let path := (← IO.getEnv "LEAN_PATH").getD ""
  let roots := (path.splitOn ":").filter (· != "")
  let deep := args.head? == some "--deep"
  let mut todo := if deep then args.drop 1 else args
  let mut seen : Std.HashSet String := {}
  while !todo.isEmpty do
    let s := todo.head!
    todo := todo.tail!
    if seen.contains s then continue
    seen := seen.insert s
    let rel := (s.replace "." "/") ++ ".olean"
    let mut found : Option System.FilePath := none
    for root in roots do
      let f : System.FilePath := System.FilePath.mk root / rel
      if ← f.pathExists then
        found := some f
        break
    let some f := found | throw (IO.userError s!"missing import {s}")
    IO.println s!"{s}\t{f}"
    if deep || !((f.toString.splitOn "/h3-toolchain-0330/").length > 1) then
      let (head, _) ← Lean.readModuleData f
      todo := head.imports.toList.map (toString ∘ (·.module)) ++ todo
