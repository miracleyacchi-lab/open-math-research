import BalancedQuotaLiteral2232
import Lean.AddDecl
import Lean.Elab.Command
import Lean.Util.FoldConsts
import OfficialAdaptiveBalancedQuota2258

open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/AdaptiveQuotaLiteral2258.olean"⟩
  let selected : List String := ["RectangularH3.Backwards107.adaptive_235_696_933_grid_2258", "RectangularH3.Backwards107.adaptive_235_696_933_hit_2258", "RectangularH3.Backwards107.adaptive_235_696_933_hit_2258._proof_1_1", "RectangularH3.Backwards107.adaptive_235_696_933_live_p22_2258", "RectangularH3.Backwards107.adaptive_235_696_933_live_p22_2258._proof_1_1", "RectangularH3.Backwards107.adaptive_235_696_933_live_p22_2258._proof_1_2", "RectangularH3.Backwards107.adaptive_235_696_933_live_p22_2258._proof_1_3", "RectangularH3.Backwards107.adaptive_235_696_933_live_p22_2258._proof_1_4", "RectangularH3.Backwards107.adaptive_235_696_933_live_p22_2258._proof_1_5", "RectangularH3.Backwards107.adaptive_235_696_933_live_p23_2258", "RectangularH3.Backwards107.adaptive_235_696_933_live_p23_2258._proof_1_1", "RectangularH3.Backwards107.adaptive_235_696_933_live_p25_2258", "RectangularH3.Backwards107.adaptive_235_696_933_live_p25_2258._proof_1_1", "RectangularH3.Backwards107.adaptive_235_696_933_not_old_quota_2258", "RectangularH3.Backwards107.adaptive_235_696_933_not_old_quota_2258._proof_1_1", "_private.AdaptiveQuotaLiteral2258.0.RectangularH3.Backwards107.keep_fixed_adaptive_2258", "_private.AdaptiveQuotaLiteral2258.0.RectangularH3.Backwards107.keep_fixed_adaptive_2258._proof_1_1"]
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


#print axioms RectangularH3.Backwards107.adaptive_235_696_933_not_old_quota_2258
