module
public import ModularMixedGroup05A1059
import all ModularMixedGroup05A1059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed05B1059 (path : String) (selected : List String) : CommandElabM Unit := do
  let (d, reg) ← liftIO <| Lean.readModuleData ⟨path⟩
  for name in selected do
    let some c := d.constants.find? (fun t => t.name.toString == name)
      | throwError "original declaration absent: {name}"
    if (← getEnv).contains c.name then
      throwError "unexpected previously imported declaration: {name}"
    match c with
    | .inductInfo info =>
      unless info.all == [info.name] && info.numNested == 0 && !info.isUnsafe do
        throwError "unsupported inductive form: {name}"
      let ctors ← info.ctors.mapM (fun n => do
        let some (.ctorInfo v) := d.constants.find? (·.name == n)
          | throwError "original constructor absent: {n}"
        pure ({name := v.name, type := v.type} : Constructor))
      liftCoreM <| Lean.addDecl (.inductDecl info.levelParams info.numParams [{name := info.name, type := info.type, ctors := ctors}] false)
      let some (.inductInfo k) := (← getEnv).find? info.name
        | throwError "kernel failed to register inductive: {name}"
      unless info.name == k.name && info.levelParams == k.levelParams && info.type == k.type && info.numParams == k.numParams && info.numIndices == k.numIndices && info.all == k.all && info.ctors == k.ctors && info.numNested == k.numNested && info.isRec == k.isRec && info.isUnsafe == k.isUnsafe && info.isReflexive == k.isReflexive do
        throwError "different checked inductive metadata: {name}"
      for n in info.ctors do
        let some (.ctorInfo orig) := d.constants.find? (·.name == n)
          | throwError "missing original constructor"
        let some (.ctorInfo checked) := (← getEnv).find? n
          | throwError "missing checked constructor"
        unless orig == checked do throwError "different constructor metadata: {n}"
      for v in d.constants do
        match v with
        | .recInfo orig =>
          if orig.all.contains info.name then
            let some (.recInfo checked) := (← getEnv).find? orig.name
              | throwError "missing checked recursor: {orig.name}"
            unless orig == checked do throwError "different recursor metadata: {orig.name}"
        | _ => pure ()
    | _ =>
      let env ← getEnv
      unless c.getUsedConstantsAsSet.toList.all (fun n => env.contains n) do
        throwError "missing exact dependency: {name}: {c.getUsedConstantsAsSet.toList.filter (fun n => !env.contains n)}"
      let dec : Declaration ← match c with
        | .thmInfo info => pure (.thmDecl info)
        | .defnInfo info =>
          if info.safety == .safe then pure (.defnDecl info)
          else throwError "non-safe definition: {name}"
        | .opaqueInfo info =>
          if !info.isUnsafe then pure (.opaqueDecl info)
          else throwError "non-safe opaque: {name}"
        | _ => throwError "unsupported declaration; no axioms: {name}"
      liftCoreM <| Lean.addDecl dec (forceExpose := match c with | .defnInfo _ => true | _ => false)
      let some checked := (← getEnv).find? c.name
        | throwError "kernel did not register declaration: {name}"
      unless checked.type == c.type && checked.levelParams == c.levelParams &&
          checked.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
        throwError "kernel declaration differs: {name}"
      match c, checked with
      | .thmInfo _, .thmInfo _ | .opaqueInfo _, .opaqueInfo _ => pure ()
      | .defnInfo v, .defnInfo w =>
        unless v.hints == w.hints && v.safety == w.safety do
          throwError "kernel reducibility/safety differs: {name}"
      | _, _ => throwError "kernel kind differs: {name}"
  let _ := reg

run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortStarlessIPointedPhysical0853.olean" ["_private.X2ActualShortStarlessIPointedPhysical0853.0.RectangularH3.X2.starless_lift_independent0853", "RectangularH3.X2.x2_actual_short_starless_i_pointed_physical0853"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessIH0ExceptionalAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_i_h0_exceptional_allg0933._proof_1_1", "RectangularH3.X2.x2_actual_starless_i_h0_exceptional_allg0933"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessIFullExitAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_i_full_exit_allg0933"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessIFullOriginalAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_i_full_original_allg0933._proof_1_1", "RectangularH3.X2.x2_actual_starless_i_full_original_allg0933._proof_1_2", "RectangularH3.X2.x2_actual_starless_i_full_original_allg0933._proof_1_3", "RectangularH3.X2.x2_actual_starless_i_full_original_allg0933._proof_1_4"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessIOriginalInput0711.olean" ["RectangularH3.X2.x2_starless_i_original_input0711._proof_1_1", "RectangularH3.X2.x2_starless_i_original_input0711"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessIFullOriginalAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_i_full_original_allg0933"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBothStarlessNativeActualPAllGGuard0933.olean" ["RectangularH3.X2.x2_actual_both_starless_native_actual_p_allg_guard0933._proof_1_1", "RectangularH3.X2.x2_actual_both_starless_native_actual_p_allg_guard0933._proof_1_2"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualAnyMixedTarget0933.olean" ["RectangularH3.X2.x2_actual_any_mixed_target0933._proof_1_1", "RectangularH3.X2.x2_actual_any_mixed_target0933"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualEmptyWPJSlots0225.olean" ["RectangularH3.X2.x2_actual_emptyWP_j_slots0225._proof_1_1", "RectangularH3.X2.x2_actual_emptyWP_j_slots0225"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortBothStarlessH0AllG0933.olean" ["RectangularH3.X2.x2_actual_short_both_starless_H0_allg0933._proof_1_1"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortH0FromThreeSlots0225.olean" ["RectangularH3.X2.x2_short_H0_from_three_slots0225._sparseCasesOn_1_1", "RectangularH3.X2.x2_short_H0_from_three_slots0225.match_1_1"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedSupportedProfile2113.olean" ["_private.X2NormalizedSupportedProfile2113.0.RectangularH3.X2.same_native_quot2113", "RectangularH3.X2.x2_normalized_supported_profile2113"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeRank2253.olean" ["RectangularH3.X2.x2_mixed_native_rank_from_active_slots2253"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedH0FinrankToRaw0143.olean" ["RectangularH3.X2.x2_mixed_H0_finrank_to_raw0143"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalH0OnRaw0225.olean" ["RectangularH3.X2.x2_short_physical_H0_on_raw0225"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortH0FromThreeSlots0225.olean" ["RectangularH3.X2.x2_short_H0_from_three_slots0225"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExceptionalFrame0134.olean" ["RectangularH3.X2.exceptional_donor_frame_0134"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessProjection2253.olean" ["RectangularH3.X2.x2_starless_projection2253._proof_1_1", "RectangularH3.X2.x2_starless_projection2253._proof_1_2", "RectangularH3.X2.x2_starless_projection2253._proof_1_3", "RectangularH3.X2.x2_starless_projection2253._proof_1_4", "RectangularH3.X2.x2_starless_projection2253"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PlainStarlessSecondaryPhysical0013.olean" ["_private.X2PlainStarlessSecondaryPhysical0013.0.RectangularH3.X2.starless_stripe_map0013", "RectangularH3.X2.x2_plain_starless_secondary_physical0013"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessGeometricH02253.olean" ["RectangularH3.X2.x2_plain_starless_geometric_H02253"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessActualShort0013.olean" ["RectangularH3.X2.x2_starless_actual_short0013"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessShortOutNext0058.olean" ["RectangularH3.X2.x2_starless_short_actual_outnext0058._proof_1_1", "RectangularH3.X2.x2_starless_short_actual_outnext0058._proof_1_2", "RectangularH3.X2.x2_starless_short_actual_outnext0058._proof_1_3", "RectangularH3.X2.x2_starless_short_actual_outnext0058._proof_1_4", "RectangularH3.X2.x2_starless_short_actual_outnext0058._proof_1_5", "RectangularH3.X2.x2_starless_short_actual_outnext0058._proof_1_6", "RectangularH3.X2.x2_starless_short_actual_outnext0058"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessShortAmbient0225.olean" ["RectangularH3.X2.x2_starless_short_ambient0225._proof_1_1", "RectangularH3.X2.x2_starless_short_ambient0225._proof_1_2", "RectangularH3.X2.x2_starless_short_ambient0225"]
run_cmd x2ReplayMixed05B1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortBothStarlessH0AllG0933.olean" ["_private.X2ActualShortBothStarlessH0AllG0933.0.RectangularH3.X2.any_g_target_card_budget0853._proof_1_1", "_private.X2ActualShortBothStarlessH0AllG0933.0.RectangularH3.X2.any_g_target_card_budget0853"]
#print axioms RectangularH3.X2.x2_starless_short_ambient0225
