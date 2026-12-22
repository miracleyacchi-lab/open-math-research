import AdaptiveQuotaLiteral2258
import Lean.AddDecl
import Lean.Elab.Command
import Lean.Util.FoldConsts
import OfficialAdaptiveRemainder2258

open Lean Elab Command
set_option Elab.async false
run_cmd do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨"/workspace/scratch/2ad3bf610b58/h3-g9-0058/FreshClosureEvenSmallP23/FreshFinal/objects/AdaptiveRemainderLive2258.olean"⟩
  let selected : List String := ["RectangularH3.Backwards107.band_still_live_remainder_2258._proof_1_1", "RectangularH3.Backwards107.band_still_live_remainder_2258._proof_1_2", "RectangularH3.Backwards107.g29_still_live_remainder_2258._proof_1_1", "RectangularH3.Backwards107.g29_still_live_remainder_2258._proof_1_2", "RectangularH3.Backwards107.remainder_14_18_159_excluded_2258", "RectangularH3.Backwards107.remainder_14_18_159_grid_2258", "RectangularH3.Backwards107.remainder_14_18_159_hit_2258", "RectangularH3.Backwards107.remainder_14_18_159_hit_2258._proof_1_1", "RectangularH3.Backwards107.remainder_14_18_159_live_2258", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_1", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_2", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_3", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_4", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_5", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_6", "RectangularH3.Backwards107.remainder_14_18_159_live_2258._proof_1_7", "RectangularH3.Backwards107.remainder_14_18_159_live_before_cut_2258", "RectangularH3.Backwards107.remainder_14_18_159_live_before_cut_2258._proof_1_1", "_private.AdaptiveRemainderLive2258.0.RectangularH3.Backwards107.still_live_remainder_2258"]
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


#print axioms RectangularH3.Backwards107.remainder_14_18_159_live_before_cut_2258
