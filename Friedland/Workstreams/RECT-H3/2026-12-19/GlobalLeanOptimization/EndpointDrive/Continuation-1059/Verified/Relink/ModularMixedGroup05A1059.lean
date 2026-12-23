module
public import ModularMixedGroup041059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed05A1059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalExtraRoster0615.olean" ["RectangularH3.X2.x2_original_extra_roster_capacity0615"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedOriginalRosterCounts0534.olean" ["RectangularH3.X2.x2_original_roster_budget_count0534._proof_1_3", "RectangularH3.X2.x2_original_roster_budget_count0534._simp_1_1", "RectangularH3.X2.x2_original_roster_budget_count0534._simp_1_2", "RectangularH3.X2.x2_original_roster_owner_count0534", "RectangularH3.X2.x2_original_roster_budget_count0534"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullOriginal0615.olean" ["RectangularH3.X2.x2_actual_marked_short_full_original0615"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeFixedFullRank0615.olean" ["RectangularH3.X2.nativeFixedFullMat0615", "RectangularH3.X2.nativeFixedFullPoly0615", "RectangularH3.X2.native_fixed_full_rank_iff0615", "RectangularH3.X2.native_fixed_full_rank_read0615"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedFixedFullGeneric0615.olean" ["RectangularH3.X2.x2_mixed_fixed_full_generic0615"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullOriginalGeneric0615.olean" ["RectangularH3.X2.x2_actual_marked_short_full_original_generic0615"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedPointedReadback0812.olean" ["RectangularH3.X2.x2_actual_marked_pointed_readback0812._proof_1_1", "RectangularH3.X2.x2_actual_marked_pointed_readback0812"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedPointedSlots0812.olean" ["RectangularH3.X2.x2_actual_marked_pointed_slots0812._proof_1_1"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualPointedReceiver0338.olean" ["RectangularH3.X2.x2_actual_pointed_receiver_target0338"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualPointedMixedTarget0812.olean" ["RectangularH3.X2.x2_actual_pointed_mixed_target0812"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedPointedSlots0812.olean" ["_private.X2ActualMarkedPointedSlots0812.0.RectangularH3.X2.pointed_target_card_budget0812._proof_1_1", "_private.X2ActualMarkedPointedSlots0812.0.RectangularH3.X2.pointed_target_card_budget0812", "RectangularH3.X2.x2_actual_marked_pointed_slots0812"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortSameRawPointedG0711.olean" ["RectangularH3.X2.x2_actual_marked_short_same_raw_pointed_g0711"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedH0ExceptionalPointedG0711.olean" ["RectangularH3.X2.x2_actual_marked_h0_exceptional_pointed_g0711"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullExitPointedG0711.olean" ["RectangularH3.X2.x2_actual_marked_short_full_exit_pointed_g0711._proof_1_1", "RectangularH3.X2.x2_actual_marked_short_full_exit_pointed_g0711._proof_1_2", "RectangularH3.X2.x2_actual_marked_short_full_exit_pointed_g0711._proof_1_3", "RectangularH3.X2.x2_actual_marked_short_full_exit_pointed_g0711"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullOriginalPointedG0711.olean" ["RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_1", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_2", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_3", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_4", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_5", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_6", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711._proof_1_7", "RectangularH3.X2.x2_actual_marked_short_full_original_pointed_g0711"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullOriginalGenericPointedG0711.olean" ["RectangularH3.X2.x2_actual_marked_short_full_original_generic_pointed_g0711"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualStarlessIFullExitAllG0933.olean" ["RectangularH3.X2.x2_actual_starless_i_full_exit_allg0933._proof_1_1", "RectangularH3.X2.x2_actual_starless_i_full_exit_allg0933._proof_1_2", "RectangularH3.X2.x2_actual_starless_i_full_exit_allg0933._proof_1_3"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedStarlessOwner2253.olean" ["RectangularH3.X2.x2_cotype_fixed_starless_owner2253"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActiveStarlessOwnerSlots2253.olean" ["RectangularH3.X2.x2_active_starless_owner_slots2253"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortStarlessIPhysical0853.olean" ["RectangularH3.X2.x2_actual_short_starless_i_physical0853._proof_1_1", "_private.X2ActualShortStarlessIPhysical0853.0.RectangularH3.X2.starless_lift_independent0853", "RectangularH3.X2.x2_actual_short_starless_i_physical0853"]
run_cmd x2ReplayMixed05A1059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualShortStarlessIPointedPhysical0853.olean" ["RectangularH3.X2.x2_actual_short_starless_i_pointed_physical0853._proof_1_1", "_private.X2ActualShortStarlessIPointedPhysical0853.0.RectangularH3.X2.pointed_starless_i_target_card_budget0853._proof_1_1", "_private.X2ActualShortStarlessIPointedPhysical0853.0.RectangularH3.X2.pointed_starless_i_target_card_budget0853"]
#print axioms RectangularH3.X2.x2_actual_short_starless_i_physical0853
