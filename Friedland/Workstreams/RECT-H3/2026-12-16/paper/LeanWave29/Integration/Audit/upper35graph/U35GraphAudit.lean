import LeanChecker

/-! Post-build provenance only. Never imported by a proof.
Read the actual .olean imports rather than inferring the closure from
source names, and check that the project has no declared axioms.
This reads declaration metadata and is not a replacement for replay. -/
open Lean

private def isBase (n : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Cli,
    `LeanSearchClient, `ImportGraph, `Plausible].any (·.isPrefixOf n)

private def audit (root : Name) : IO Unit := do
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut count := 0
  let mut ext := 0
  let mut numDecls := 0
  while !todo.isEmpty do
    let some n := todo.head? | throw <| IO.userError "empty traversal"
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if isBase n then
      IO.println s!"base {n}"
      ext := ext+1
      continue
    let file ← findOLean n
    let mut fnames := #[file]
    let sFile := OLeanLevel.server.adjustFileName file
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName file
      if (← pFile.pathExists) then fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    let some pub := parts[0]? | throw <| IO.userError s!"missing public data {n}"
    let some all := parts.back? | throw <| IO.userError s!"missing final data {n}"
    for i in pub.1.imports do
      IO.println s!"edge {n} {i.module}"
      todo := i.module :: todo
    for c in all.1.constNames, ci in all.1.constants do
      match ci with
      | .axiomInfo _ => throw <| IO.userError s!"project axiom: {c}"
      | _ => pure ()
      numDecls := numDecls+1
    count := count+1
    IO.println s!"module {n} {all.1.constants.size}"
  IO.println s!"PASS project_modules {count} direct_base_modules {ext} declarations {numDecls}"

#eval audit `U35Final
