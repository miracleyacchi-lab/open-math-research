import Lean.CoreM
import Lean.Replay

/-! Replay several modules with a common base. The modules after the
separator are new to the environment, in dependency order. The driver
checks both hashes and transitive dependencies of the base before use.
The result is recorded separately from leanchecker. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base := args.takeWhile (· != "--replay")
  let todo := args.drop (base.length+1)
  if todo.isEmpty then throw <| IO.userError "missing targets"
  let imports : Array Import := #[{module := `Mathlib}] ++ base.toArray.map (fun x => {module := x.toName})
  let mut env ← importModules imports {} 0
  let mut seen : NameSet := {}
  let mut total := 0
  let mut skipped := 0
  for arg in base do
    seen := seen.insert arg.toName
  for arg in todo do
    let n := arg.toName
    if env.header.moduleNames.contains n then
      throw <| IO.userError s!"already loaded {n}"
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
  IO.println s!"OK {todo.length} modules {total} constants {skipped} unsafe or partial skipped by Lean.Replay"
