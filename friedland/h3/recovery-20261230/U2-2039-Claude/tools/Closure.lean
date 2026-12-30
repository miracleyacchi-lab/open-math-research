import Lean
open Lean
partial def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := (args.map String.toName).toArray
  let mut missing : Array Name := #[]
  let mut parent : Std.HashMap Name Name := {}
  let mut found := 0
  while h : stack.size > 0 do
    let m := stack.back
    stack := stack.pop
    if seen.contains m then continue
    seen := seen.insert m
    let path? ← (do let p ← findOLean m; if ← p.pathExists then pure (some p) else pure none) <|> pure none
    let some path := path? | do missing := missing.push m; continue
    found := found + 1
    let (md, _) ← readModuleData path
    for i in md.imports do
      unless seen.contains i.module do
        stack := stack.push i.module
        unless parent.contains i.module do parent := parent.insert i.module m
  IO.println s!"found {found} missing {missing.size}"
  IO.FS.writeFile "closure_parent.tsv" (String.intercalate "\n" (parent.toList.map fun (a,b) => s!"{a}\t{b}"))
  for m in missing do
    let mut chain := [m]
    let mut cur := m
    for _ in [0:60] do
      match parent.get? cur with
      | some p => chain := p :: chain; cur := p
      | none => break
    IO.println s!"MISSING {m} <- {chain}"
