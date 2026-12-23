module
public import ModularMixedGroup011059
import all ModularMixedGroup001059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed021059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.nativeZUsed0203.eq_1"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOriginalThirdSeed1702.olean" ["RectangularH3.X2.cotype_original_third_seed1702"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedReceiverThirdOnRaw0143.olean" ["RectangularH3.X2.x2_mixed_receiver_third_on_raw0143._sparseCasesOn_1_1", "RectangularH3.X2.x2_mixed_receiver_third_on_raw0143.match_1_1", "RectangularH3.X2.x2_mixed_receiver_third_on_raw0143"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNativeRankRead0245.olean" ["RectangularH3.X2.Coord0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePolyReceiver0245.olean" ["RectangularH3.X2.nativeYDen0245", "RectangularH3.X2.nativeZDen0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralNumerators0134.olean" ["RectangularH3.X2.LiteralDonor0134.evalAt"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.NativePivotGuard0203.anchorOffBasic", "RectangularH3.X2.NativePivotGuard0203.slopeDistinct"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualH0Numerator0203.olean" ["RectangularH3.X2.X2RawReceiver0134.evalRecord0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalColumnScale0203.olean" ["RectangularH3.X2.LiteralDonor0134.scaleYZ0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2WholeFreeScale0245.olean" ["RectangularH3.X2.X2RawReceiver0134.scaleFactors0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralNumerators0134.olean" ["_private.X2LiteralNumerators0134.0.RectangularH3.X2.eval_cleared_column0134", "RectangularH3.X2.primary_numerator_sound0134", "RectangularH3.X2.secondary_numerator_sound0134"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualH0Numerator0203.olean" ["RectangularH3.X2.actual_h0_mark_numerator_readback0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NonzeroColumnScale0203.olean" ["RectangularH3.X2.rank_eq_of_nonzero_column_scale0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualH0Numerator0203.olean" ["RectangularH3.X2.actual_h0_numerator_rank0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RawGraph0245.olean" ["RectangularH3.X2.evalFrame0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePolyReceiver0245.olean" ["RectangularH3.X2.native_y_frame_poly0245", "RectangularH3.X2.native_z_frame_poly0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedPivotNumerator0203.olean" ["RectangularH3.X2.pivot_det_eval0203", "RectangularH3.X2.pivotTopEqv0203._proof_1", "RectangularH3.X2.pivot_mulVecLin_bijective0203", "RectangularH3.X2.pivotTopEqv0203", "_private.X2NormalizedPivotNumerator0203.0.RectangularH3.X2.adjugate_eval_multiplier0203", "_private.X2NormalizedPivotNumerator0203.0.RectangularH3.X2.eval_mulVec0203", "_private.X2NormalizedPivotNumerator0203.0.RectangularH3.X2.eval_adj_mulVec0203", "RectangularH3.X2.pivot_numerator_readback0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RawGraph0245.olean" ["RectangularH3.X2.split_poly_eval0245", "RectangularH3.X2.raw_graph_tail_eval0245", "RectangularH3.X2.raw_graph_top_eval0245", "RectangularH3.X2.raw_graph_top_bijective0245", "RectangularH3.X2.raw_graph_numerator_eval0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNativeRankRead0245.olean" ["_private.X2ActualNativeRankRead0245.0.RectangularH3.X2.literal_quot_congr0245", "RectangularH3.X2.eval_native_projected_polynomial0245", "RectangularH3.X2.nativeProjectedPolynomial0245.eq_1"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedFullFreeAction0203.olean" ["RectangularH3.X2.normalizedFullFree0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalColumnScale0203.olean" ["RectangularH3.X2.ordinary_scale_yz0203", "RectangularH3.X2.primary_scale_yz0203", "RectangularH3.X2.secondary_scale_yz0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2WholeFreeScale0245.olean" ["RectangularH3.X2.core_scale_factors0245", "RectangularH3.X2.whole_free_scale_factors_rank0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeProfileMatrix0245.olean" ["RectangularH3.X2.native_profile_rank_read0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePivotGuard0245.olean" ["_private.X2NativePivotGuard0245.0.RectangularH3.X2.top_det_iff0245", "RectangularH3.X2.native_y_det_iff0245", "RectangularH3.X2.native_z_det_iff0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralYRank2033.olean" ["RectangularH3.X2.X2RawReceiver0134.yProject2033"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralYProjection2033.olean" ["RectangularH3.X2.x2YRows2033._proof_1", "RectangularH3.X2.x2YRows2033._proof_2", "RectangularH3.X2.x2YRows2033", "RectangularH3.X2.x2_ordinary_y_rows2033", "RectangularH3.X2.x2_primary_y_rows2033", "RectangularH3.X2.x2_secondary_y_rows2033"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralYRank2033.olean" ["RectangularH3.X2.x2_core_y_rows2033"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralYProjection2033.olean" ["RectangularH3.X2.x2_y_rows_inj2033"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralYRank2033.olean" ["RectangularH3.X2.x2_literal_profile_y_rank2033"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePhysicalRank2113.olean" ["RectangularH3.X2.x2_native_physical_rank2113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedSameRawRank0411.olean" ["RectangularH3.X2.x2_mixed_same_raw_rank0411"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortPhysicalH0SameRaw0450.olean" ["RectangularH3.X2.x2_short_physical_H0_same_raw0450"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortH0ThreeSlotsSameRaw0450.olean" ["RectangularH3.X2.x2_short_H0_from_three_slots_same_raw0450"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortSameRaw0450.olean" ["RectangularH3.X2.x2_actual_marked_short_same_raw0450"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExceptionalLiteralFree0453.olean" ["RectangularH3.X2.exceptional_literal_Hall0453._proof_1_1", "RectangularH3.X2.exceptional_literal_free_range0453", "RectangularH3.X2.exceptional_literal_Hall0453"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExceptionalBasicImage0450.olean" ["RectangularH3.X2.nativeBasicLift0203.eq_1", "RectangularH3.X2.x2_exceptional_basic_image_read0450"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedSameRawExceptional0450.olean" ["RectangularH3.X2.x2_marked_same_raw_exceptional0450._proof_1_1", "RectangularH3.X2.x2_marked_same_raw_exceptional0450"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedH0Exceptional0534.olean" ["RectangularH3.X2.x2_actual_marked_h0_exceptional0534"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortFullExit0615.olean" ["RectangularH3.X2.x2_actual_marked_short_full_exit0615._proof_1_1", "RectangularH3.X2.x2_actual_marked_short_full_exit0615._proof_1_2", "RectangularH3.X2.x2_actual_marked_short_full_exit0615._proof_1_3"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualWitnessJointTopR21949.olean" ["RectangularH3.X2.actual_witness_joint_top1858"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualWitnessTopSplit1949.olean" ["RectangularH3.X2.actual_witness_top_split1858._proof_1_1", "RectangularH3.X2.actual_witness_top_split1858"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedActualYTop0411.olean" ["RectangularH3.X2.x2_mixed_actual_y_top0411._proof_1_2", "RectangularH3.X2.x2_mixed_actual_y_top0411"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeNeighborQuot1702.olean" ["RectangularH3.X2.cotypeNeighborQuot1702.eq_1", "RectangularH3.X2.cotype_neighbor_quot1702"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeActualBanks1949.olean" ["RectangularH3.X2.x2_cotype_actual_banks1949"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedOwnerKernel0338.olean" ["RectangularH3.X2.x2_mixed_owner_frame_range0338"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeForcedNativeKernel1444.olean" ["RectangularH3.X2.x2_cotype_forced_native_kernel1444"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeNativeRankDim1858.olean" ["RectangularH3.X2.x2_cotype_native_rank_dim1858._proof_1_1", "RectangularH3.X2.x2_cotype_native_rank_dim1858"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedOwnerKernel0338.olean" ["RectangularH3.X2.x2_mixed_owner_kernel_rank_open0338"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedChartPhysicalKernel0338.olean" ["RectangularH3.X2.x2_mixed_chart_physical_kernel0338"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedOwnerSourcePoly0338.olean" ["RectangularH3.X2.x2MixedOwnerSourcePoly0338", "RectangularH3.X2.x2_mixed_owner_source_poly_read0338"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeSourceOpen0338.olean" ["RectangularH3.X2.x2_mixed_native_source_open0338"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNormalizedReceiver0203.olean" ["RectangularH3.X2.NativePivotGuard0203.anchorOffStar"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePivotGuard0245.olean" ["RectangularH3.X2.NativeSlopeGuard0245", "RectangularH3.X2.nativeSepPoly0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePivotWitness0203.olean" ["_private.X2NativePivotWitness0203.0.RectangularH3.X2.top_of_standard_receiver0203", "RectangularH3.X2.native_pivot_guard_witness0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativePivotGuard0245.olean" ["RectangularH3.X2.native_sep_eval_iff0245._simp_1_2", "RectangularH3.X2.native_sep_eval_iff0245._simp_1_3", "RectangularH3.X2.native_sep_eval_iff0245._simp_1_4", "RectangularH3.X2.native_sep_eval_iff0245._simp_1_5", "RectangularH3.X2.native_sep_eval_iff0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedPivotOpen0338.olean" ["RectangularH3.X2.x2_mixed_pivot_open_from_y0338._sparseCasesOn_1_1", "RectangularH3.X2.x2_mixed_pivot_open_from_y0338.match_1_1", "RectangularH3.X2.x2_mixed_pivot_open_from_y0338"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedActualFullGuard0411.olean" ["RectangularH3.X2.x2_mixed_actual_full_guard0411"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeFixedBasicRank0534.olean" ["RectangularH3.X2.nativeFixedBasicPoly0534", "RectangularH3.X2.native_fixed_basic_rank_read0534"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FixedBasicResidualGeneric0615.olean" ["RectangularH3.X2.x2_mixed_fixed_basic_lower_generic0615._proof_1_1", "RectangularH3.X2.x2_mixed_fixed_basic_lower_generic0615._proof_1_2", "RectangularH3.X2.x2_mixed_fixed_basic_lower_generic0615"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedQuotient0203.olean" ["RectangularH3.X2.normalized_quot_onto0203", "RectangularH3.X2.actual_normalized_quot_onto0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedFullOwnerProjection0615.olean" ["RectangularH3.X2.x2_mixed_full_owner_projection0615"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExactCounts0113.olean" ["RectangularH3.X1.sum_ownerCounts0113._simp_1_2", "RectangularH3.X1.sum_ownerCounts0113", "RectangularH3.X1.actual_selected_hall_rank0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RadoSteps0113.olean" ["RectangularH3.X1.quotient_hall_step0113._proof_1_1", "RectangularH3.X1.quotient_hall_step0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RadoFiniteTransport0113.olean" ["RectangularH3.X1.finite_quotient_hall_step0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RadoLift0113.olean" ["RectangularH3.X1.lift_and_append_quotient_representatives0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FiniteVectorRado0134.olean" ["_private.X2FiniteVectorRado0134.0.RectangularH3.X1.finite_rado_card0134._proof_1_1", "_private.X2FiniteVectorRado0134.0.RectangularH3.X1.finite_rado_card0134._proof_1_2", "_private.X2FiniteVectorRado0134.0.RectangularH3.X1.finite_rado_card0134._proof_1_3", "_private.X2FiniteVectorRado0134.0.RectangularH3.X1.finite_rado_card0134._proof_1_4", "_private.X2FiniteVectorRado0134.0.RectangularH3.X1.singleton_representative0134._proof_1_1", "_private.X2FiniteVectorRado0134.0.RectangularH3.X1.singleton_representative0134", "_private.X2FiniteVectorRado0134.0.RectangularH3.X1.finite_rado_card0134", "RectangularH3.X1.finite_vector_rado0134"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameH0Representatives0134.olean" ["RectangularH3.X1.x2_original_representatives_of_profile0134", "RectangularH3.X1.x2_original_free_third_values0134"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBasicZInstall0245.olean" ["RectangularH3.X2.X2RawReceiver0134.installBasicZ0245.match_1", "RectangularH3.X2.X2RawReceiver0134.installBasicZ0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2LiteralDonor0134.olean" ["RectangularH3.X2.LiteralDonor0134.casesOn", "RectangularH3.X2.LiteralDonor0134.noConfusionType", "RectangularH3.X2.LiteralDonor0134.noConfusion", "RectangularH3.X2.LiteralDonor0134.mk.noConfusion", "RectangularH3.X2.LiteralDonor0134.mk.inj", "RectangularH3.X2.LiteralDonor0134.mk.injEq"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBasicZInstall0245.olean" ["RectangularH3.X2.install_z_of_not_owner0245", "RectangularH3.X2.basic_install_same_core0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeRadoConsume0245.olean" ["RectangularH3.X2.literalAugProfile0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1ExchangeDifferences0113.olean" ["RectangularH3.X1.antitone_difference_of_exchange0113._proof_1_1", "RectangularH3.X1.antitone_difference_of_exchange0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1ActualRankStep0113.olean" ["RectangularH3.X1.swap_midpoint_of_submodule_witness0113._proof_1_1", "RectangularH3.X1.swap_midpoint_of_submodule_witness0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1BoxEndpoint0113.olean" ["RectangularH3.X1.box_nonnegative_of_witnessed_concavity0113._proof_1_1", "RectangularH3.X1.box_nonnegative_of_witnessed_concavity0113._proof_1_2"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1DiscreteConcavity0113.olean" ["RectangularH3.X1.endpoint_lower_of_discrete_concavity0113._proof_1_1", "RectangularH3.X1.endpoint_lower_of_discrete_concavity0113._proof_1_2", "RectangularH3.X1.endpoint_lower_of_discrete_concavity0113._proof_1_3", "RectangularH3.X1.endpoint_lower_of_discrete_concavity0113._proof_1_4", "RectangularH3.X1.endpoint_lower_of_discrete_concavity0113._proof_1_5", "RectangularH3.X1.endpoint_lower_of_discrete_concavity0113._proof_1_6", "RectangularH3.X1.endpoint_lower_of_discrete_concavity0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1BoxEndpoint0113.olean" ["RectangularH3.X1.box_nonnegative_of_witnessed_concavity0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1RankEnvelope0113.olean" ["RectangularH3.X1.x1_rank_envelope0113._proof_1_1", "RectangularH3.X1.x1_rank_envelope0113._proof_1_2", "_private.X1RankEnvelope0113.0.RectangularH3.X1.sum_update_cast0113", "RectangularH3.X1.x1_rank_envelope0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X1WitnessedRankEnvelope0113.olean" ["RectangularH3.X1.x1_rank_envelope_of_actual_exchanges0113"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualCountFibres0245.olean" ["RectangularH3.X2.actualBasicFibre0245", "RectangularH3.X2.actualBasicFibre0245.eq_1"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBoxAddress1237.olean" ["RectangularH3.X2.actual_subset_with_counts1237._simp_1_1"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ExactCounts0113.olean" ["RectangularH3.X1.ownerCounts0113.eq_1"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualCountFibres0245.olean" ["RectangularH3.X2.actual_basic_fibre_filter0245", "RectangularH3.X2.card_actual_basic_fibre0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedFullFreeAction0203.olean" ["RectangularH3.X2.packBasicSelections0203"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualCountFibres0245.olean" ["RectangularH3.X2.packBasicSelections0203.eq_1", "RectangularH3.X2.pack_actual_basic_fibres0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualBoxAddress1237.olean" ["RectangularH3.X2.actual_subset_with_counts1237"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NativeRadoConsume0245.olean" ["RectangularH3.X2.literal_profile_quotient_read0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryFullFree0245.olean" ["RectangularH3.X2.ordinary_full_free_top0245", "RectangularH3.X2.literal_ordinary_profile_saturates0245"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2HallOrdinaryOneWitness1237.olean" ["RectangularH3.X2.literal_hall_ordinary_face_of_one1237"]
run_cmd x2ReplayMixed021059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualExchangeSets0245.olean" ["RectangularH3.X2.actual_roster_exchange0245._proof_1_1", "RectangularH3.X2.actual_roster_exchange0245._proof_1_2", "_private.X2ActualExchangeSets0245.0.RectangularH3.X2.actual_basic_fibre_pack0245._simp_1_1", "_private.X2ActualExchangeSets0245.0.RectangularH3.X2.actual_basic_fibre_pack0245", "_private.X2ActualExchangeSets0245.0.RectangularH3.X2.actual_owner_count_insert0245"]
#print axioms RectangularH3.X2.actual_roster_exchange0245._proof_1_2
