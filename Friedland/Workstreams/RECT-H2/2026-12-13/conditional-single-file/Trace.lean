import RectTail
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[`ResearchVerification.Friedland.RectH2.DenseSupportWitness.exact_of_remaining_gates]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some k := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[k.toNat]!
    if !([`RectKnown, `RectRest, `RectTail].contains m) then continue
    if let some info := env.find? n then
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then todo := todo.push dep
      IO.println s!"USE {m} {n}"
      if let some r ← findDeclarationRanges? n then
        IO.println s!"RANGE {m} {r.range.pos.line} {r.range.endPos.line} {n}"
  for k in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[k]!
    if !([`RectKnown, `RectRest, `RectTail].contains m) then continue
    for n in env.header.moduleData[k]!.constNames do
      if let some r ← findDeclarationRanges? n then
        IO.println s!"ALL {m} {r.range.pos.line} {r.range.endPos.line} {n}"
