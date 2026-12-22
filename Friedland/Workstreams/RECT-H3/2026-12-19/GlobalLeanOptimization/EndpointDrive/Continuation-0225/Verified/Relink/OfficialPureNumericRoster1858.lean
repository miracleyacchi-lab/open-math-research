import Lean.AddDecl
import Lean.Elab.Command
import Lean.Util.FoldConsts
import OfficialEvenPureQuota1858
import PureNumericRoster1858

open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-scope-0058/AltCanonical/OfficialPureNumericRoster1858.olean"⟩
  let selected : List String := ["RectangularH3.Backwards107.odd9_pure_roster_actual_hit1858._proof_1_1", "RectangularH3.Backwards107.official_after_pure_numeric_roster_1858", "RectangularH3.Backwards107.pureNumericRosterHit1858", "RectangularH3.Backwards107.scopeAfterPureNumericRoster1858", "RectangularH3.Backwards107.valid_pure_numeric_roster1858"]
  let mut remaining := d.constants.filter (fun c => selected.contains c.name.toString)
  unless remaining.size == selected.length do
    throwError "selected name count mismatch"
  while !remaining.isEmpty do
    let mut next := #[]
    for c in remaining do
      let env ← getEnv
      if env.contains c.name then
        throwError "unexpected already imported declaration {c.name}"
      if c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) then
        let dec : Declaration ← match c with
          | .thmInfo info => pure (.thmDecl info)
          | .defnInfo info =>
            if info.safety == .safe then pure (.defnDecl info)
            else throwError "non-safe definition {c.name}"
          | .opaqueInfo info =>
            if !info.isUnsafe then pure (.opaqueDecl info)
            else throwError "non-safe opaque {c.name}"
          | _ => throwError "unsupported declaration {c.name}; no axioms"
        liftCoreM <| Lean.addDecl dec
        let some checked := (← getEnv).find? c.name
          | throwError "kernel did not register {c.name}"
        unless checked.type == c.type && checked.levelParams == c.levelParams &&
            checked.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
          throwError "kernel declaration differs {c.name}"
        match c, checked with
        | .thmInfo _, .thmInfo _ | .defnInfo _, .defnInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
        | _, _ => throwError "kernel kind differs {c.name}"
      else next := next.push c
    if next.size == remaining.size then
      throwError "unavailable true proof dependency for {next.map (·.name)}"
    remaining := next
  let _ := reg


#print axioms RectangularH3.Backwards107.official_after_pure_numeric_roster_1858
