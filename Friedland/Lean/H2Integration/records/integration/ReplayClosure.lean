import Lean.CoreM
import Lean.Replay

/-! Supplement to leanchecker for the non-module Lean sources in this project.
Load only Mathlib, then replay the local constants from the files in topological
order. Reject missing imports and any user-declared axiom. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut env ← importModules #[{module := `Mathlib}] {} 0
  let mut seen : NameSet := {}
  let mut total := 0
  let mut skipped := 0
  for arg in args do
    let n := arg.toName
    let file ← findOLean n
    if ← (OLeanLevel.server.adjustFileName file).pathExists then
      throw <| IO.userError s!"split module unsupported: {n}"
    let data ← readModuleDataParts #[file]
    if h : data.size ≠ 1 then
      throw <| IO.userError s!"missing data for {n}"
    else
      let (m, _) := data[0]
      for imp in m.imports do
        let dep := imp.module
        unless dep.getRoot == `Mathlib || dep.getRoot == `Lean || dep.getRoot == `Std ||
            dep.getRoot == `Init || seen.contains dep do
          throw <| IO.userError s!"{n} depends on missing input {dep}"
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for name in m.constNames, ci in m.constants do
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"local axiom {name} in {n}"
        if ci.isUnsafe || ci.isPartial then
          skipped := skipped+1
        cs := cs.insert name ci
      env ← env.replay cs
      total := total + cs.size
      seen := seen.insert n
      IO.println s!"REPLAYED {n} {cs.size}"
      (← IO.getStdout).flush
  IO.println s!"OK {args.length} modules {total} constants {skipped} unsafe or partial skipped by Lean.Replay"
