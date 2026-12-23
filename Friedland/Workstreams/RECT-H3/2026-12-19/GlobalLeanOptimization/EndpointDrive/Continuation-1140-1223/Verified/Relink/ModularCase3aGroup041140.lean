module
public import ModularCase3aGroup031140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a041140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFinalActualRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_5", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_7", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_8", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_9", "RectangularH3.SharedSpine.Literal.actual_case3a_grid.match_1_11", "RectangularH3.SharedSpine.Literal.actual_case3a_grid.match_1_17", "RectangularH3.SharedSpine.Literal.actual_case3a_grid.match_1_21"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSelectedFlag.olean" ["RectangularH3.SharedSpine.selectedTerm._proof_1", "RectangularH3.SharedSpine.selectedTerm._proof_2", "RectangularH3.SharedSpine.selectedTerm._proof_3", "RectangularH3.SharedSpine.selectedTerm._proof_4", "RectangularH3.SharedSpine.selectedTerm"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFormula4AtNativePoint.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_formula4_at_native_point._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_formula4_at_native_point._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_formula4_at_native_point._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_formula4_at_native_point._proof_1_4"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeJ.olean" ["RectangularH3.SharedSpine.Literal.actual_native_contact_J_readback"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNormalRows.olean" ["RectangularH3.SharedSpine.Literal.actualNormalRows.match_1", "RectangularH3.SharedSpine.Literal.actualNormalRows.match_3", "RectangularH3.SharedSpine.Literal.actualNormalRows.match_5", "RectangularH3.SharedSpine.Literal.actualNormalRows"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiftContactDifferential.olean" ["RectangularH3.SharedSpine.Literal.pairedLiftDifferential._proof_1", "RectangularH3.SharedSpine.Literal.pairedLiftDifferential", "RectangularH3.SharedSpine.Literal.lift_velocity_mem_contact_of_differential_zero"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialContact.olean" ["RectangularH3.SharedSpine.Literal.normalPairing", "RectangularH3.SharedSpine.Literal.oneMarkedLiftPolynomial.match_1", "RectangularH3.SharedSpine.Literal.pencilValue", "RectangularH3.SharedSpine.Literal.oneMarkedLiftPolynomial", "RectangularH3.SharedSpine.Literal.coeff_one_mul_complex", "RectangularH3.SharedSpine.Literal.differentiated_normal_kill", "RectangularH3.SharedSpine.Literal.oneMarkedLiftPolynomial_coeff_one", "RectangularH3.SharedSpine.Literal.oneMarked_original_normal_kill"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSamePolynomialContact.olean" ["RectangularH3.SharedSpine.Literal.pairedLiftDifferential_raw_eq._simp_1_1", "RectangularH3.SharedSpine.Literal.pairedLiftDifferential_raw_eq"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialNormalFixed.olean" ["RectangularH3.SharedSpine.Literal.rawNormal_polynomial_probe"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialRankCurve.olean" ["RectangularH3.SharedSpine.polynomial_rank_curve_maps_ker._simp_1_1", "RectangularH3.SharedSpine.polynomial_rank_curve_maps_ker._simp_1_2"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialRankColumn.olean" ["RectangularH3.SharedSpine.zero_column_polynomial_rank_curve._simp_1_1", "RectangularH3.SharedSpine.zero_column_polynomial_rank_curve"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialRankCurve.olean" ["RectangularH3.SharedSpine.polynomial_rank_curve_maps_ker"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialNormalFixed.olean" ["RectangularH3.SharedSpine.Literal.rank_bounded_literal_normal_hfixed"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSamePolynomialContact.olean" ["RectangularH3.SharedSpine.Literal.fixed_lift_contact_of_same_polynomial_sections"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNormalRows.olean" ["RectangularH3.SharedSpine.Literal.literalPolyLiftTerm", "RectangularH3.SharedSpine.Literal.literalArmCoeffs", "RectangularH3.SharedSpine.Literal.actualNormalRows_transpose_apply", "RectangularH3.SharedSpine.Literal.normalPairing_of_actual_normal_rows", "RectangularH3.SharedSpine.Literal.oneLabelPencil", "RectangularH3.SharedSpine.Literal.otherRawLift", "RectangularH3.SharedSpine.Literal.normalPairing_of_one_label_actual_rows"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialContact.olean" ["RectangularH3.SharedSpine.Literal.coeff_zero_mul_complex"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiteralTangent.olean" ["RectangularH3.SharedSpine.Literal.Triple", "RectangularH3.SharedSpine.Literal.sumD"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOriginalNormalFamily.olean" ["RectangularH3.SharedSpine.Literal.one_marked_base_readback"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPivotMinors.olean" ["RectangularH3.SharedSpine.bordered_minors_zero_of_infinite_rank_bound._proof_1_1", "RectangularH3.SharedSpine.bordered_minors_zero_of_infinite_rank_bound"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiteralPivotKernel.olean" ["RectangularH3.SharedSpine.fixed_pivot_section_original_indices"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOriginalNormalFamily.olean" ["RectangularH3.SharedSpine.Literal.contact_of_original_fixed_pivot_family"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactActualTwoMaxima.olean" ["RectangularH3.SharedSpine.Literal.oneLabelPencil_eval_zero_original"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualMaximalMark.olean" ["RectangularH3.SharedSpine.Literal.originalNormal_eval"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialRankExtend.olean" ["RectangularH3.SharedSpine.polynomial_matrix_rank_bound_of_infinite"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineRawNormalRankExtend.olean" ["RectangularH3.SharedSpine.polynomial_linear_rank_bound_of_infinite", "RectangularH3.SharedSpine.Literal.raw_normal_rank_bound_of_infinite"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactActualTwoMaxima.olean" ["RectangularH3.SharedSpine.Literal.contact_of_actual_two_maxima"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualProjectedPureRaw.olean" ["RectangularH3.SharedSpine.Literal.original_pure_lift_of_coordinate_quotient", "RectangularH3.SharedSpine.Literal.original_pure_lift_of_projected_tensor"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualProjectedPureContact.olean" ["RectangularH3.SharedSpine.Literal.contact_of_actual_projected_pure_lift"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPureRadical.olean" ["RectangularH3.SharedSpine.Literal.mem_actualRawJ", "RectangularH3.SharedSpine.Literal.actual_projected_pure_lift_mem_image_rawJ"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeAllPure.olean" ["RectangularH3.SharedSpine.Literal.actual_native_all_pure_lifts"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNativeNormalReverse.olean" ["RectangularH3.SharedSpine.Literal.actual_native_normal_readback_from_zero_chart._simp_1_1"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOriginalNormalReverseRows.olean" ["RectangularH3.SharedSpine.Literal.actual_original_normal_rows_of_annihilation._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_original_normal_rows_of_annihilation"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineRawNormalOriginalSurj.olean" ["RectangularH3.SharedSpine.Literal.rawNormal_surjective_original"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNativeNormalReverse.olean" ["RectangularH3.SharedSpine.Literal.actual_native_normal_readback_from_zero_chart"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeMaximal.olean" ["RectangularH3.SharedSpine.Literal.actual_native_maximal_at_same_zero_chart"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactSamePointInputs.olean" ["RectangularH3.SharedSpine.Literal.actual_contact_inputs_same_zero_chart"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactCoefficient.olean" ["RectangularH3.SharedSpine.actual_contact_coefficient_from_pure_lifts._proof_1_1", "RectangularH3.SharedSpine.actual_contact_coefficient_from_pure_lifts._proof_1_2"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactKernelGap.olean" ["RectangularH3.SharedSpine.actual_contact_zero_kernel_gap._proof_1_1", "RectangularH3.SharedSpine.contactToProjectedTangents._proof_1", "RectangularH3.SharedSpine.contactToProjectedTangents._proof_2", "RectangularH3.SharedSpine.contactToProjectedTangents", "RectangularH3.SharedSpine.contactToProjectedTangents_apply"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSelectedFlag.olean" ["RectangularH3.SharedSpine.selectedTerm_apply"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactKernelGap.olean" ["RectangularH3.SharedSpine.contact_kernel_equiv_actual_projected", "RectangularH3.SharedSpine.actual_contact_zero_kernel_gap"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactPureLift.olean" ["RectangularH3.SharedSpine.contact_tensor_ker_contained_of_annihilators._simp_1_1", "RectangularH3.SharedSpine.contact_tensor_ker_contained_of_annihilators"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineArbitraryRankPencil.olean" ["RectangularH3.SharedSpine.linear_rank_pencil_maps_ker._simp_1_1", "RectangularH3.SharedSpine.linear_rank_pencil_maps_ker._simp_1_2"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineRankPencil.olean" ["RectangularH3.SharedSpine.zero_column_rank_pencil"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineArbitraryRankPencil.olean" ["RectangularH3.SharedSpine.linear_rank_pencil_maps_ker"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactActualContain.olean" ["RectangularH3.SharedSpine.pure_lift_of_maximal_normal._simp_1_1", "RectangularH3.SharedSpine.pure_lift_of_maximal_normal", "RectangularH3.SharedSpine.contain_of_maximal_normal_and_contact"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactIdentity.olean" ["RectangularH3.SharedSpine.contact_tensor_projection", "RectangularH3.SharedSpine.ker_rTensor_complex._simp_1_1", "RectangularH3.SharedSpine.rTensor_injective_complex", "RectangularH3.SharedSpine.ker_rTensor_complex", "RectangularH3.SharedSpine.literal_contact_dimension_identity._proof_1_1", "RectangularH3.SharedSpine.literal_contact_dimension_identity"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactCoefficient.olean" ["RectangularH3.SharedSpine.actual_contact_coefficient_from_pure_lifts"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideSpan.olean" ["RectangularH3.SharedSpine.actual_outside_contact_span_of_pure_lifts._proof_1_1", "RectangularH3.SharedSpine.actual_outside_contact_span_of_pure_lifts._proof_1_2", "RectangularH3.SharedSpine.actual_outside_contact_span_of_pure_lifts"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aOutsideSpanOnContactPoint.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_outside_span_and_contact_charge"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNormalPencilLinearized.olean" ["RectangularH3.SharedSpine.Literal.actual_all_mark_normal_pencil", "RectangularH3.SharedSpine.Literal.actual_all_mark_normal_pencil_linearized._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_all_mark_normal_pencil_linearized._simp_1_3", "RectangularH3.SharedSpine.Literal.actual_all_mark_normal_pencil_linearized"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPivotPrescribedJet.olean" ["RectangularH3.SharedSpine.coeff_one_mv_original", "RectangularH3.SharedSpine.fixed_pivot_section_original_jet"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualAllMarkPrescribed.olean" ["RectangularH3.SharedSpine.Literal.actual_all_mark_normal_prescribed_jet"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualLocalContactMovement.olean" ["RectangularH3.SharedSpine.Literal.actual_hessian_operator._proof_1", "RectangularH3.SharedSpine.Literal.actual_hessian_operator._proof_2", "RectangularH3.SharedSpine.Literal.actual_hessian_operator._proof_3", "RectangularH3.SharedSpine.Literal.actual_hessian_operator", "RectangularH3.SharedSpine.Literal.actual_hessian_operator_symmetric"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactCancel.olean" ["RectangularH3.SharedSpine.Literal.rawThird_cancel_hessian"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualLocalContactMovement.olean" ["RectangularH3.SharedSpine.Literal.actual_local_contact_movement"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPairLinearizationExtend.olean" ["RectangularH3.SharedSpine.Literal.actual_pair_linearization_extend_zero_chart"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactMovementNormalCurve.olean" ["RectangularH3.SharedSpine.Literal.actual_contact_movement_normal_curve"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactAnnihilatorOriginalLift.olean" ["RectangularH3.SharedSpine.Literal.actual_contact_annihilator_original_lift"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideSameM.olean" ["RectangularH3.SharedSpine.Literal.actual_singular_support_at._proof_1", "RectangularH3.SharedSpine.Literal.actual_singular_support_at._proof_2", "RectangularH3.SharedSpine.Literal.actual_singular_support_at._proof_3", "RectangularH3.SharedSpine.Literal.actual_singular_support_at._proof_4", "RectangularH3.SharedSpine.Literal.actual_singular_support_at._proof_5", "RectangularH3.SharedSpine.Literal.actual_singular_support_at"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCommonRadical.olean" ["_private.SharedSpineCommonRadical.0.RectangularH3.SharedSpine.Literal.Jet", "RectangularH3.SharedSpine.Literal.formJet", "_private.SharedSpineCommonRadical.0.RectangularH3.SharedSpine.Literal.jadd", "_private.SharedSpineCommonRadical.0.RectangularH3.SharedSpine.Literal.jmul", "RectangularH3.SharedSpine.Literal.pairDerivativeJet", "RectangularH3.SharedSpine.Literal.formJet_pairDerivative_snd"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideSameM.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_contact_mem_same_M"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualStationaryNormalCurve.olean" ["RectangularH3.SharedSpine.Literal.actual_radical_velocities_stationary_normal_curve"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportSingular.olean" ["RectangularH3.SharedSpine.Literal.actual_raw_singular_support._proof_1", "RectangularH3.SharedSpine.Literal.actual_raw_singular_support._proof_2", "RectangularH3.SharedSpine.Literal.actual_raw_singular_support._proof_3", "RectangularH3.SharedSpine.Literal.actual_raw_singular_support"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportRestrictJet.olean" ["RectangularH3.SharedSpine.Literal.original_support_restrict_rows"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideFromCurves.olean" ["RectangularH3.SharedSpine.Literal.actual_support_restrictions_regular_along_curves"]
run_cmd x2ReplayCase3a041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOriginalSupportMemberJet.olean" ["RectangularH3.SharedSpine.Literal.original_support_member_test", "RectangularH3.SharedSpine.Literal.original_support_member_test.eq_1"]
#print axioms RectangularH3.SharedSpine.Literal.actual_radical_velocities_stationary_normal_curve
