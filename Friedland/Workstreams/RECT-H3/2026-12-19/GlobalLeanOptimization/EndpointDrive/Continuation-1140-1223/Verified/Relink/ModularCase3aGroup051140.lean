module
public import ModularCase3aGroup041140
import all ModularCase3aGroup041140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a051140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportRestrictJet.olean" ["RectangularH3.SharedSpine.Literal.original_support_restrict_rows_apply"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportSingular.olean" ["RectangularH3.SharedSpine.Literal.actual_initial_support_restrict_kernel"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOriginalSupportMemberJet.olean" ["RectangularH3.SharedSpine.Literal.original_support_member_test_coeff_one", "RectangularH3.SharedSpine.Literal.original_support_member_singularity_jet"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportRestrictJet.olean" ["RectangularH3.SharedSpine.Literal.actual_support_member_jet_from_restrict_pivot"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportJetAllVel.olean" ["RectangularH3.SharedSpine.Literal.original_support_jet_all_velocity_tests"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideFromCurves.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_mem_same_M_from_physical_curves"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRawNormalRankLower.olean" ["RectangularH3.SharedSpine.Literal.actual_raw_normal_rank_lower_guard"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportCurvesFromMax.olean" ["RectangularH3.SharedSpine.Literal.actual_support_restriction_eval", "RectangularH3.SharedSpine.Literal.actual_support_curves_regular_of_joint_raw_maxima"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactCharge.olean" ["RectangularH3.SharedSpine.contact_charge_cleared", "RectangularH3.SharedSpine.exact_contact_to_charge"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineExactMovement.olean" ["RectangularH3.SharedSpine.proper_movement_of_contact_dimensions", "RectangularH3.SharedSpine.formula4_of_contact_dimensions"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOutsideFlag.olean" ["RectangularH3.SharedSpine.outside_contact_projects_onto"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSameFlag.olean" ["RectangularH3.SharedSpine.same_contact_flag_lower._proof_1_1"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSelectedFlag.olean" ["RectangularH3.SharedSpine.selectedTerm_injective._simp_1_1", "RectangularH3.SharedSpine.selectedTerm_injective", "RectangularH3.SharedSpine.selected_contact_kernel_dim"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSameFlag.olean" ["RectangularH3.SharedSpine.same_contact_flag_lower"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSameContactCharge.olean" ["RectangularH3.SharedSpine.formula4_from_same_contact_flag"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFormula4AtNativePoint.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_formula4_at_native_point"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aGridFromNativePoint.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_10", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_11", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_4", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_5", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_6", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_7", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_8", "RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point._proof_1_9"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCharge.olean" ["RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_1", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_10", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_2", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_3", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_4", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_5", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_6", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_7", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_8", "RectangularH3.SharedSpine.actual_half_width_no_charge._proof_1_9", "RectangularH3.SharedSpine.halfCap.eq_1", "RectangularH3.SharedSpine.cast_halfK"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/ThirdReducedActualBudget.olean" ["RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_1", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_10", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_11", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_12", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_2", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_3", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_4", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_5", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_6", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_7", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_8", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict._proof_1_9", "RectangularH3.LowDeficit.ThirdReducedTail.expected_remainder_strict"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFloor.olean" ["RectangularH3.SharedSpine.halfHighAlpha._proof_1_1", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_2", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_3", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_4", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_5", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_6", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_7", "RectangularH3.SharedSpine.halfHighAlpha._proof_1_8", "RectangularH3.SharedSpine.halfHighAlpha"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineExactArithmetic.olean" ["RectangularH3.SharedSpine.charge_ratio_cross_mono"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineChargeReduction.olean" ["RectangularH3.SharedSpine.charge_reduce_to_knee"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineExactArithmetic.olean" ["RectangularH3.SharedSpine.exact_corner_contradictions"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineChargeReduction.olean" ["RectangularH3.SharedSpine.half_width_knee_contradiction", "RectangularH3.SharedSpine.half_width_no_charge"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCharge.olean" ["RectangularH3.SharedSpine.actual_half_width_no_charge"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aGridFromNativePoint.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_grid_from_native_point"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aLiteralWitnesses.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_literal_witnesses._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_literal_witnesses._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_literal_witnesses._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_literal_witnesses.match_1_4"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualLocalSupportRankSymmetry.olean" ["RectangularH3.SharedSpine.Literal.actual_local_support_rank_bound_all_labels", "RectangularH3.SharedSpine.Literal.actual_local_support_rank_max_exists"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualLocalSupportChartTransfer.olean" ["RectangularH3.SharedSpine.Literal.actual_local_support_witness_transfer_between_normal_charts"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideRelabel.olean" ["RectangularH3.SharedSpine.Literal.actual_normal_relabel_rank_kernel"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideRows.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_fixed_rows_of_third_span._simp_1_1"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideRelabel.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_relabel_selected"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualThirdSpanGuard.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_selected_of_third_span"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideRows.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_fixed_rows_of_third_span"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideMinorPolynomial.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_minor_transfer"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRawConormalRankMv.olean" ["RectangularH3.SharedSpine.Literal.actual_raw_conormal_rank_mv_guard"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aLiteralWitnesses.olean" ["_private.SharedSpineCase3aLiteralWitnesses.0.RectangularH3.SharedSpine.Literal.some_eval_ne", "RectangularH3.SharedSpine.Literal.actual_case3a_literal_witnesses"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualMaximalMark.olean" ["RectangularH3.SharedSpine.Literal.original_maximal_mark_and_all_pencils"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualTwoMaximaExist.olean" ["RectangularH3.SharedSpine.Literal.original_actual_two_maxima_exist"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aOriginalMaxConormal.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_original_max_conormal"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactSchubertCount.olean" ["RectangularH3.SharedSpine.ActualNormalContactReadback", "RectangularH3.SharedSpine.ActualNormalContactReadback.frame"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aSchubertAtLiteralSupportRelink1237.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_schubert_at_literal_support._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_at_literal_support._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_at_literal_support._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_at_literal_support._proof_1_4"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aSchubertCoordinateRepair.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_schubert_invertible_coordinates"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineRawPairNormalQuotient.olean" ["RectangularH3.SharedSpine.raw_pair_normal_is_quotient_annihilator"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aSchubertRawToNative.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_schubert_raw_to_native"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCase3aSupportDimension.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_support_dimension"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactSchubertCount.olean" ["RectangularH3.SharedSpine.ActualNormalContactReadback.X", "RectangularH3.SharedSpine.ActualNormalContactReadback.addX", "RectangularH3.SharedSpine.ActualNormalContactReadback.modX", "RectangularH3.SharedSpine.ActualNormalContactReadback.coord", "RectangularH3.SharedSpine.ActualNormalContactReadback.finiteX", "RectangularH3.SharedSpine.ActualNormalContactReadback.support", "RectangularH3.SharedSpine.ActualNormalContactReadback.tangent", "RectangularH3.SharedSpine.ActualNormalContactReadback.localSupport_dim", "RectangularH3.SharedSpine.ActualNormalContactReadback.physical", "RectangularH3.SharedSpine.ActualNormalContactReadback.support_dim", "RectangularH3.SharedSpine.ActualNormalContactReadback.tangent_dim", "RectangularH3.SharedSpine.actualContactFrame_injective._proof_1_1", "RectangularH3.SharedSpine.actualContactFrame_injective._proof_1_2", "RectangularH3.SharedSpine.actualContactFrame_injective"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSameSupportSchubert.olean" ["RectangularH3.SharedSpine.same_support_schubert_plane_of_local_support._proof_1_1", "RectangularH3.SharedSpine.same_support_schubert_plane_of_local_support._proof_1_2"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalIncidence.olean" ["RectangularH3.SharedSpine.schubert_dual_intersection_dimension._proof_1_1", "RectangularH3.SharedSpine.schubert_dual_intersection_dimension"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSameSupportSchubert.olean" ["RectangularH3.SharedSpine.same_support_schubert_plane_of_local_support"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertIncidence.olean" ["RectangularH3.SharedSpine.SchubertCharts", "RectangularH3.SharedSpine.SchubertVars", "RectangularH3.SharedSpine.nestedFrameChart"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertEliminate.olean" ["RectangularH3.SharedSpine.polynomial_image_proper_of_card_lt", "RectangularH3.SharedSpine.finite_polynomial_images_proper"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertIncidence.olean" ["RectangularH3.SharedSpine.nestedFramePolynomial", "RectangularH3.SharedSpine.nestedFramePolynomial_eval", "RectangularH3.SharedSpine.nested_frame_chart_obstruction._proof_1_1", "RectangularH3.SharedSpine.nested_frame_chart_obstruction._proof_1_2", "RectangularH3.SharedSpine.nested_frame_chart_obstruction._proof_1_3", "RectangularH3.SharedSpine.nested_frame_chart_obstruction._proof_1_4", "RectangularH3.SharedSpine.nested_frame_chart_obstruction._proof_1_5", "RectangularH3.SharedSpine.nested_frame_chart_obstruction._proof_1_6"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertCount.olean" ["RectangularH3.SharedSpine.schubert_frame_chart_count._proof_1_1", "RectangularH3.SharedSpine.schubert_frame_chart_count._proof_1_2", "RectangularH3.SharedSpine.schubert_frame_chart_count._proof_1_3", "RectangularH3.SharedSpine.schubert_frame_chart_count._proof_1_4", "RectangularH3.SharedSpine.schubert_frame_chart_count", "RectangularH3.SharedSpine.schubert_frame_chart_lt._proof_1_1", "RectangularH3.SharedSpine.schubert_frame_chart_lt"]
run_cmd x2ReplayCase3a051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertIncidence.olean" ["RectangularH3.SharedSpine.nested_frame_chart_obstruction", "RectangularH3.SharedSpine.chartShear", "RectangularH3.SharedSpine.chartShearEquiv._proof_1"]
#print axioms RectangularH3.SharedSpine.nested_frame_chart_obstruction
