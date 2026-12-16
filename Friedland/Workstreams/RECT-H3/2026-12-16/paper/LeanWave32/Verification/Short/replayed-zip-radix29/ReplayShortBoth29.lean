import LeanChecker

/-!
Post-build audit only. Traverse the real .olean imports of the terminal module.
Load only external libraries as the base; replay the project declarations using
Lean 4.33.1's Environment.replay. This driver is not imported into any proof.
-/
open Lean

private def externalImport (n : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Cli,
    `LeanSearchClient, `ImportGraph, `Plausible].any (·.isPrefixOf n)

private def projectClosure (root target root2 target2 : Name) : IO Unit := do
  let mut todo := [root, root2]
  let mut seen : NameSet := {}
  let mut ext : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut skipped := 0
  while !todo.isEmpty do
    let some n := todo.head? | throw <| IO.userError "empty traversal list"
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if externalImport n then
      ext := ext.push {module := n}
      continue
    let mFile ← findOLean n
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if (← pFile.pathExists) then fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    let some pub := parts[0]? | throw <| IO.userError s!"no data: {n}"
    let some all := parts.back? | throw <| IO.userError s!"no private data: {n}"
    for i in pub.1.imports do todo := i.module :: todo
    for c in all.1.constNames, ci in all.1.constants do
      if let some prior := declarations[c]? then
        unless prior.type == ci.type do throw <| IO.userError s!"conflicting declarations: {c}"
      match ci with
      | .axiomInfo _ => throw <| IO.userError s!"project axiom: {c}"
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
      declarations := declarations.insert c ci
    count := count+1
    IO.println s!"project {n}"
  IO.println s!"project_modules {count} unique_declarations {declarations.size} external_imports {ext.size} excluded_unsafe_or_partial {skipped}"
  let (_,state) ← (importModulesCore ext).run
  let base ← finalizeImport state ext {} 0 false false (isModule := true)
  if base.contains target || base.contains target2 then throw <| IO.userError "terminal already in external base"
  for n in seen do
    if !externalImport n && (base.header.moduleNames.contains n) then
      throw <| IO.userError s!"project module present in external base: {n}"
  let some (.thmInfo source) := declarations[target]? | throw <| IO.userError "terminal not in closure"
  let result ← base.replay declarations
  let kernel := result.toKernelEnv
  let some (.thmInfo checked) := kernel.find? target | throw <| IO.userError "terminal not replayed"
  unless source.type == checked.type && source.value == checked.value do
    throw <| IO.userError "terminal differs from original"
  let some (.thmInfo source2) := declarations[target2]? | throw <| IO.userError "terminal 2 absent"
  let some (.thmInfo checked2) := kernel.find? target2 | throw <| IO.userError "terminal 2 not replayed"
  unless source2.type == checked2.type && source2.value == checked2.value do
    throw <| IO.userError "terminal 2 differs from original"
  let mut verified := 0
  for (n,ci) in declarations do
    if ci.isUnsafe || ci.isPartial then continue
    let some checked := kernel.find? n | throw <| IO.userError s!"constant not replayed: {n}"
    unless checked.type == ci.type do throw <| IO.userError s!"type mismatch: {n}"
    verified := verified + 1
  IO.println s!"verified_constants {verified}"
  IO.println s!"kernel_replay_pass {target}"
  IO.println s!"kernel_replay_pass {target2}"

#eval projectClosure `OrbitFiveRadixSound29 `RectangularH3.OrbitFixed28.Five.Radix29.has_block
  `OrbitZipSound29 `RectangularH3.OrbitFixed28.Five.Packed.good_zip
