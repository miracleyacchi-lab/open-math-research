module
public import ModularMixedGroup021059
import all ModularMixedGroup021059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed031059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualExchangeSets0245.olean" ["RectangularH3.X2.actual_roster_exchange0245"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualExchangeRanks0245.olean" ["RectangularH3.X2.literal_rank_exchange0245"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2HallEnvelopeOneOrd1300.olean" ["RectangularH3.X2.literal_X2_envelope_one_minor1300"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FixedBasicResidualGeneric0615.olean" ["RectangularH3.X2.x2_fixed_basic_remaining0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.ownerSitePerm0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["_private.X2NativeParameterAction0203.0.RectangularH3.X2.nativeRename0203.match_1", "_private.X2NativeParameterAction0203.0.RectangularH3.X2.nativeRename0203", "RectangularH3.X2.nativeCoordPerm0203._proof_1", "RectangularH3.X2.nativeCoordPerm0203._proof_2", "RectangularH3.X2.nativeCoordPerm0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.LiteralDonor0134.relabel"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134.relabel._proof_1"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RawCoordinateRelabel0113.olean" ["RectangularH3.X2.coordRelabel._proof_1", "RectangularH3.X2.coordRelabel._proof_2", "RectangularH3.X2.coordRelabel._proof_3", "RectangularH3.X2.coordRelabel._proof_4", "RectangularH3.X2.coordRelabel._proof_5", "RectangularH3.X2.coordRelabel"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134.relabel"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedFullFreeAction0203.olean" ["RectangularH3.X2.pack_basic_relabel0203._simp_1_1", "RectangularH3.X2.pack_basic_relabel0203._simp_1_2", "RectangularH3.X2.pack_basic_relabel0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2EligibleBasicAction1300.olean" ["_private.X2EligibleBasicAction1300.0.RectangularH3.X2.eligible_perm_finset1300", "RectangularH3.X2.actual_eligible_basic_action1300"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["RectangularH3.X2.decode_native_coordinate_action0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2GenericRankOrbits0113.olean" ["RectangularH3.X2.rank_attains_max_0113"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2GuardedRelativeRank0113.olean" ["RectangularH3.X2.generic_relative_rank_on_guard_0113"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedQuotient0203.olean" ["RectangularH3.X2.actual_pivot_guard_orbit0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["_private.X2ActualNormalizedReceiver0203.0.RectangularH3.X2.frame_family_orbit0203", "_private.X2ActualNormalizedReceiver0203.0.RectangularH3.X2.native_y_marked_frame_orbit0203", "_private.X2ActualNormalizedReceiver0203.0.RectangularH3.X2.native_z_used_frame_orbit0203", "RectangularH3.X2.native_pivot_guard_action0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.primaryMarkPerm0134._proof_1", "RectangularH3.X2.primaryMarkPerm0134._proof_2", "RectangularH3.X2.primaryMarkPerm0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.literal_ordinary_relabel0134", "RectangularH3.X2.coordRelabel_apply_forward0134", "RectangularH3.X2.literal_slope_relabel_apply0134", "RectangularH3.X2.literal_speed_relabel_apply0134", "RectangularH3.X2.literal_y_relabel_apply0134", "RectangularH3.X2.literal_z_relabel_apply0134", "RectangularH3.X2.ownerSitePerm_basic0134", "RectangularH3.X2.literal_primary_difference_relabel0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.primary_bank_relabel0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.literal_secondary_difference_relabel0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2H0LiteralBanks0134.olean" ["RectangularH3.X2.secondary_bank_relabel0134", "RectangularH3.X2.literal_core_columns_relabel0134", "_private.X2H0LiteralBanks0134.0.RectangularH3.X2.span_eq_of_renaming0134", "RectangularH3.X2.literal_core_span_relabel0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.core_span_orbit0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualFullFreeOrbit0134.olean" ["RectangularH3.X2.free_basic_y_orbit0134", "RectangularH3.X2.augmented_full_free_rank_orbit0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedQuotient0203.olean" ["RectangularH3.X2.normalized_quot_frame_orbit0203", "RectangularH3.X2.actual_normalized_quot_orbit0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["_private.X2ActualNormalizedReceiver0203.0.RectangularH3.X2.actual_frame_congr0203", "RectangularH3.X2.normalized_physical_row_orbit0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedFullFreeAction0203.olean" ["RectangularH3.X2.normalized_full_free_rank_orbit0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ConstrainedEligibleProfile2113.olean" ["RectangularH3.X2.native_constrained_eligible_profile2113"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedHallActualProfile0450.olean" ["RectangularH3.X2.x2_mixed_hall_actual_profile0450._proof_1_2"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeKernelFrame0203.olean" ["RectangularH3.X2.native_coefficient_frame_span0203", "RectangularH3.X2.native_basic_lift_equivariant0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RawCoordinateRelabel0113.olean" ["RectangularH3.X2.relabeledBasis._proof_1", "RectangularH3.X2.relabeledBasis"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeKernelFrame0203.olean" ["RectangularH3.X2.native_full_Y_relabel0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2KernelChartOrbit0134.olean" ["RectangularH3.X2.project_relabeled_frame0134", "RectangularH3.X2.relabel_kernel0134"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeKernelFrame0203.olean" ["RectangularH3.X2.native_supported_kernel_relabel0203", "RectangularH3.X2.native_full_kernel_frame_relabel0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeParameterAction0203.olean" ["RectangularH3.X2.native_coordinate_guard_action0203"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerAssignment1444.olean" ["RectangularH3.X2.cotypeOwnerAssignment1444.match_1", "RectangularH3.X2.cotypeOwnerAssignment1444"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeActualNativeChart1444.olean" ["RectangularH3.X2.x2CotypeRawAssignment1444.match_1", "RectangularH3.X2.x2CotypeRawAssignment1444"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OwnerCofactorAction1328.olean" ["RectangularH3.X2.owner_cofactor_label_action1328"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeBasicSlopeClear1419.olean" ["RectangularH3.X2.x2_cotype_basic_cleared_action1419"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFullOutSource1444.olean" ["RectangularH3.X2.x2_full_out_source_action1444"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFullOutOrbit1444.olean" ["RectangularH3.X2.x2_cotype_full_out_orbit1444"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeOrbit0338.olean" ["RectangularH3.X2.x2_mixed_owner_assignment_action0338"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeHInv0338.olean" ["RectangularH3.X2.x2_mixed_native_chart_orbit0338", "RectangularH3.X2.x2_mixed_native_hInv0338"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryComplementBlock0258.olean" ["RectangularH3.X2.x2_ordinary_block_projection0258"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSelectedProjection0411.olean" ["RectangularH3.X2.x2_mixed_selected_projection0411"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SelectedBasicRoster0411.olean" ["RectangularH3.X2.x2_selected_basic_roster0411"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedHallActualProfile0450.olean" ["RectangularH3.X2.x2_mixed_hall_actual_profile0450"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBasicZInstall0245.olean" ["RectangularH3.X2.X2RawReceiver0134.installBasicZ0245.eq_1", "RectangularH3.X2.actualNormalizedQuot0203.congr_simp", "RectangularH3.X2.install_same_native_guard0245"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedInstallBasicRaw0450.olean" ["RectangularH3.X2.x2_mixed_install_basic_on_raw0450._sparseCasesOn_1_1", "RectangularH3.X2.x2_mixed_install_basic_on_raw0450.match_1_1", "RectangularH3.X2.x2_mixed_install_basic_on_raw0450", "RectangularH3.X2.x2_mixed_install_normalized_basic_on_raw0450"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedMaximalBasicRankWitness0615.olean" ["RectangularH3.X2.x2_mixed_maximal_basic_rank_witness0615._proof_1_1", "RectangularH3.X2.x2_mixed_maximal_basic_rank_witness0615._proof_1_6", "RectangularH3.X2.x2_mixed_maximal_basic_rank_witness0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullExit0615.olean" ["RectangularH3.X2.x2_mixed_maximal_basic_carry_inputs0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExactPureResidualCarry1521.olean" ["RectangularH3.X2.exact_pure_residual_carry1521"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualPrimaryExtraDeform0534.olean" ["RectangularH3.X2.x2_actual_primary_extra_deform0534"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualResidualDeform0615.olean" ["_private.X2ActualResidualDeform0615.0.RectangularH3.X2.range_sum_elim0615", "RectangularH3.X2.x2_actual_residual_deform0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeResidualCarry0615.olean" ["RectangularH3.X2.x2_literal_core_extra_preserve0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AugmentedRawRank0134.olean" ["RectangularH3.X2.X2RawReceiver0134.casesOn"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualSourceShear0534.olean" ["RectangularH3.X2.x2_actual_source_shear0534._sparseCasesOn_1_1", "RectangularH3.X2.x2_actual_source_shear0534.match_1_1", "RectangularH3.X2.x2_actual_source_shear0534"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualInvertibleSource0615.olean" ["RectangularH3.X2.x2_actual_invertible_source0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeLocalWitness2253.olean" ["RectangularH3.X2.cotypeMixedOwnerFrame2253.congr_simp", "RectangularH3.X2.x2_mixed_native_local_witness2253._sparseCasesOn_1_1", "RectangularH3.X2.x2_mixed_native_local_witness2253.match_1_1", "RectangularH3.X2.x2_mixed_native_local_witness2253"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeExtraInstall0615.olean" ["RectangularH3.X2.x2_native_extra_install0615._sparseCasesOn_1_1", "RectangularH3.X2.x2_native_extra_install0615.match_1_1", "RectangularH3.X2.x2_native_extra_install0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeResidualCarry0615.olean" ["_private.X2NativeResidualCarry0615.0.RectangularH3.X2.native_frame_congr0615", "RectangularH3.X2.x2_native_residual_carry0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryComplementBlock0258.olean" ["RectangularH3.X2.x2_ordinary_complement_block0258._proof_1_1", "RectangularH3.X2.x2_ordinary_complement_block0258"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryMixedBlockOpen0258.olean" ["RectangularH3.X2.x2_ordinary_mixed_block_open0258"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryNoneSelectedWitness0338.olean" ["RectangularH3.X2.x2_ordinary_none_selected_witness0338"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryNoneBlockGeneric0338.olean" ["RectangularH3.X2.x2_ordinary_none_block_generic0338"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryPointedSelectedWitness0338.olean" ["RectangularH3.X2.x2_ordinary_pointed_selected_witness0338"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryPointedBlockGeneric0338.olean" ["RectangularH3.X2.x2_ordinary_pointed_block_generic0338"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullExit0615.olean" ["RectangularH3.X2.x2_actual_marked_short_full_exit0615"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullOriginal0615.olean" ["RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_1", "RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_2", "RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_3", "RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_4", "RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_5", "RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_6", "RectangularH3.X2.x2_actual_marked_short_full_original0615._proof_1_7"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortBudget0450.olean" ["RectangularH3.X2.MarkedShortBudget0450", "RectangularH3.X2.x2_actual_marked_short_budget0450._proof_1_1", "RectangularH3.X2.x2_actual_marked_short_budget0450._proof_1_2"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperFloorRoster2159.olean" ["RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_1", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_2", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_3", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_4", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_5", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_6", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_7", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_8", "RectangularH3.X2.x2_paper_floor_marked_inputs2159._proof_1_9"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/EarlyBalancedOwners100.olean" ["RectangularH3.EarlyTransport46.balanced_owner_pair_expr100._proof_1_1", "RectangularH3.EarlyTransport46.balanced_owner_pair_expr100", "RectangularH3.EarlyTransport46.balanced_owner_pair_bounds100"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperFloorRoster2159.olean" ["RectangularH3.X2.x2_paper_floor_outgoing2159._proof_1_1", "RectangularH3.X2.x2_paper_floor_outgoing2159", "RectangularH3.X2.x2_paper_floor_marked_inputs2159"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortNativeFloorDims0258.olean" ["RectangularH3.X2.x2_short_native_floor_dims0258._proof_1_1", "RectangularH3.X2.x2_short_native_floor_dims0258"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortBudget0450.olean" ["_private.X2ActualMarkedShortBudget0450.0.RectangularH3.X2.sub_intersection_dim0534._proof_1_1", "_private.X2ActualMarkedShortBudget0450.0.RectangularH3.X2.sub_intersection_dim0534", "RectangularH3.X2.x2_actual_marked_short_budget0450"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OriginalMarkedLedger0534.olean" ["RectangularH3.X2.x2_marked_short_original_input0534._proof_1_1"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualReceiverPlane0450.olean" ["RectangularH3.X2.x2_actual_receiver_plane0450._proof_1_1", "RectangularH3.X2.x2_actual_receiver_plane0450._proof_1_2", "RectangularH3.X2.x2_actual_receiver_plane0450._proof_1_3", "RectangularH3.X2.x2_actual_receiver_plane0450._proof_1_4", "RectangularH3.X2.x2_actual_receiver_plane0450._proof_1_5", "RectangularH3.X2.x2_actual_receiver_plane0450"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortBudget0450.olean" ["RectangularH3.X2.MarkedShortBudget0450.hCap", "RectangularH3.X2.MarkedShortBudget0450.hDimj", "RectangularH3.X2.MarkedShortBudget0450.hGap", "RectangularH3.X2.MarkedShortBudget0450.hK", "RectangularH3.X2.MarkedShortBudget0450.hKj", "RectangularH3.X2.MarkedShortBudget0450.hN", "RectangularH3.X2.MarkedShortBudget0450.hNextDim", "RectangularH3.X2.MarkedShortBudget0450.hOutDim", "RectangularH3.X2.MarkedShortBudget0450.hPos", "RectangularH3.X2.MarkedShortBudget0450.hRoomj", "RectangularH3.X2.MarkedShortBudget0450.hSmall", "RectangularH3.X2.MarkedShortBudget0450.hSmallj", "RectangularH3.X2.MarkedShortBudget0450.hW", "RectangularH3.X2.MarkedShortBudget0450.hbud", "RectangularH3.X2.MarkedShortBudget0450.hbudj", "RectangularH3.X2.MarkedShortBudget0450.hgt", "RectangularH3.X2.MarkedShortBudget0450.hgtj", "RectangularH3.X2.MarkedShortBudget0450.hr", "RectangularH3.X2.MarkedShortBudget0450.hrj"]
run_cmd x2ReplayMixed031059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalCoreRank0134.olean" ["RectangularH3.X2.actualReceiverEquiv0134._proof_1", "RectangularH3.X2.actualReceiverEquiv0134._proof_2"]
#print axioms RectangularH3.X2.MarkedShortBudget0450.hrj
