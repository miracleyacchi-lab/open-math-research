import LeanChecker

/-!
Adapted from ReplayShortFree32 (ReplayClosure28 family). Targeted transitive proof audit only. Traverse the real .olean imports of the terminal modules.
Load only external libraries as the base; replay every project declaration reached by the specified theorem terms, their types and their inductive blocks using
Lean 4.33.1's Environment.replay. This driver is not imported into any proof.
-/
open Lean

private def externalImport (n : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Cli,
    `LeanSearchClient, `ImportGraph, `Plausible].any (·.isPrefixOf n)

private def projectClosure (roots targets : List Name) : IO Unit := do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut ext : Array Import := #[]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut origins : Std.HashMap Name Name := {}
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
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"excluded_by_lean_replay {n} {c}"
        skipped := skipped + 1
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"unchecked placeholder dependency: {c}"
      declarations := declarations.insert c ci
      origins := origins.insert c n
    count := count+1
    IO.println s!"project {n}"
  IO.println s!"project_modules {count} unique_declarations {declarations.size} external_imports {ext.size} excluded_unsafe_or_partial {skipped}"
  let (_,state) ← (importModulesCore ext).run
  let base ← finalizeImport state ext {} 0 false false (isModule := true)
  for target in targets do
    if base.contains target then throw <| IO.userError "terminal already in external base"
  for (n, ci) in declarations do
    if ci.isUnsafe || ci.isPartial then
      if base.contains n then throw <| IO.userError s!"excluded helper preloaded: {n}"
  for n in seen do
    if !externalImport n && (base.header.moduleNames.contains n) then
      throw <| IO.userError s!"project module present in external base: {n}"
  let scanned := declarations
  let mut proof : Std.HashMap Name ConstantInfo := {}
  let mut need := targets
  let mut hit : NameSet := {}
  while !need.isEmpty do
    let some n := need.head? | throw <| IO.userError "bad worklist"
    need := need.tail
    if proof.contains n then continue
    let some ci := scanned[n]? | do
      unless base.contains n do throw <| IO.userError s!"unresolved name: {n}"
      continue
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe proof dependency: {n}"
    if base.contains n then throw <| IO.userError s!"project dependency shadowed: {n}"
    let some owner := origins[n]? | throw <| IO.userError s!"no owner for: {n}"
    if owner == `PairUnion33 then IO.println s!"needed_jet {n}"
    unless hit.contains owner do
      hit := hit.insert owner
      IO.println s!"needed_project {owner}"
    proof := proof.insert n ci
    for k in ci.getUsedConstantsAsSet do need := k :: need
    if let .inductInfo v := ci then need := v.all ++ need
  IO.println s!"scanned_constants {scanned.size} proof_dependencies {proof.size}"
  declarations := proof
  let result ← base.replay declarations
  let kernel := result.toKernelEnv
  for target in targets do
    let some (.thmInfo source) := declarations[target]? | throw <| IO.userError s!"terminal not in closure: {target}"
    let some (.thmInfo checked) := kernel.find? target | throw <| IO.userError s!"terminal not replayed: {target}"
    unless source.type == checked.type && source.value == checked.value do
      throw <| IO.userError s!"terminal differs from original: {target}"
  let mut verified := 0
  for (n,ci) in declarations do
    if ci.isUnsafe || ci.isPartial then continue
    let some checked := kernel.find? n | throw <| IO.userError s!"constant not replayed: {n}"
    unless checked.type == ci.type do throw <| IO.userError s!"type mismatch: {n}"
    verified := verified + 1
  unless verified == declarations.size do
    throw <| IO.userError "declaration accounting mismatch"
  IO.println s!"verified_constants {verified}"
  for target in targets do IO.println s!"kernel_replay_pass {target}"

#eval projectClosure [`KitGrid57]
  [`RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Kit57.discharge,
   `RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam.relaxed_grid,
   `RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam.terms_grid,
   `RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam.kit_to_grid,
   `RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam.six_one,
   `RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam.six_seam,
   `RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam.signed_grid]
