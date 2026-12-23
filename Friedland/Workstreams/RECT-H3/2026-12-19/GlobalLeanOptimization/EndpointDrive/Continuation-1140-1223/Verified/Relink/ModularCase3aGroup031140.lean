module
public import ModularCase3aGroup021140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a031140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarAppendEigen.olean" ["RectangularH3.SharedSpine.scalarFirstLaterSplit", "RectangularH3.SharedSpine.scalarOldArray", "RectangularH3.SharedSpine.scalarOldArray.eq_1", "RectangularH3.SharedSpine.scalar_append_eigen_rows_actual._abel_1_2"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineAllEigenRadialsFixed.olean" ["RectangularH3.SharedSpine.sharedLaterTarget._proof_1", "RectangularH3.SharedSpine.sharedLaterTarget"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarAppendEigen.olean" ["RectangularH3.SharedSpine.scalar_append_eigen_rows_actual"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineAllEigenRadialsFixed.olean" ["RectangularH3.SharedSpine.sharedLaterTarget.eq_1", "RectangularH3.SharedSpine.shared_all_later_eigen_radials._abel_1_1", "RectangularH3.SharedSpine.shared_all_later_eigen_radials"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarAppendEigen.olean" ["RectangularH3.SharedSpine.scalar_append_eigen_factored_roster"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockTensorReadback.olean" ["RectangularH3.SharedSpine.shiftBlockFirstFactor.match_1", "RectangularH3.SharedSpine.shiftBlockFirstFactor"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLiteral.olean" ["RectangularH3.SharedSpine.blockRho", "RectangularH3.SharedSpine.blockTau"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockTensorReadback.olean" ["RectangularH3.SharedSpine.shiftBlockSecondFactor.match_1", "RectangularH3.SharedSpine.shiftBlockSecondFactor"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockFixedFirstRows.olean" ["RectangularH3.SharedSpine.shiftBlock_fixed_first_P_onto"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLiteral.olean" ["RectangularH3.SharedSpine.ShiftBlockRaw", "RectangularH3.SharedSpine.shiftBlockAdjacent", "RectangularH3.SharedSpine.shiftBlockOrdinary"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockTensorReadback.olean" ["RectangularH3.SharedSpine.shiftBlockTensorRows._proof_3", "RectangularH3.SharedSpine.shiftBlockTensorRows._proof_4", "RectangularH3.SharedSpine.shiftBlockTensorRows.match_1", "RectangularH3.SharedSpine.shiftBlockTensorRows._proof_5", "RectangularH3.SharedSpine.shiftBlockTensorRows._proof_6", "RectangularH3.SharedSpine.shiftBlockTensorRows", "RectangularH3.SharedSpine.shiftBlock_raw_batch_commutes._simp_1_2"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLiteral.olean" ["RectangularH3.SharedSpine.shiftBlockCore._proof_1", "RectangularH3.SharedSpine.shiftBlockCore"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockwise.olean" ["RectangularH3.SharedSpine.shiftBlockwiseCore._proof_1", "RectangularH3.SharedSpine.shiftBlockwiseCore"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockTensorReadback.olean" ["RectangularH3.SharedSpine.shiftBlock_raw_batch_commutes"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLiteral.olean" ["RectangularH3.SharedSpine.shiftBlockCore_surjective", "RectangularH3.SharedSpine.shiftBlockObserveP._proof_1", "RectangularH3.SharedSpine.shiftBlockObserveP._proof_2", "RectangularH3.SharedSpine.shiftBlockObserveP", "RectangularH3.SharedSpine.shiftBlockObserveP_adjacent._proof_1_1", "RectangularH3.SharedSpine.shiftBlockObserveP_adjacent", "RectangularH3.SharedSpine.shiftBlockObserveP_ordinary", "RectangularH3.SharedSpine.shiftBlockObserveQ._proof_1", "RectangularH3.SharedSpine.shiftBlockObserveQ._proof_2", "RectangularH3.SharedSpine.shiftBlockObserveQ", "RectangularH3.SharedSpine.shiftBlockRadials_independent._simp_1_1", "RectangularH3.SharedSpine.shiftBlockRadials_independent", "RectangularH3.SharedSpine.blockWeight_single", "RectangularH3.SharedSpine.shiftBlockAdjacent.eq_1", "RectangularH3.SharedSpine.shiftBlockCore_rankOne._abel_1_2", "RectangularH3.SharedSpine.shiftBlockCore_rankOne", "RectangularH3.SharedSpine.shiftBlockCore_radial_adjacent", "RectangularH3.SharedSpine.shiftBlockOrdinary.eq_1", "RectangularH3.SharedSpine.shiftBlockCore_radial_ordinary", "RectangularH3.SharedSpine.shiftBlockRadials_span_exact_kernel._proof_1_1", "RectangularH3.SharedSpine.shiftBlockRadials_span_exact_kernel"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockwise.olean" ["RectangularH3.SharedSpine.shiftBlockwiseCore_factored_basis"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockTensorReadback.olean" ["RectangularH3.SharedSpine.shiftBlock_scalar_batch_factored_kernel"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockFixedFirstRows.olean" ["RectangularH3.SharedSpine.shiftBlock_fixed_first_rows_factored"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFixedPShiftCountedRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_fixedP_Q_raw_from_original_shift_counted"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFloor.olean" ["RectangularH3.SharedSpine.halfExtra._proof_1_1", "RectangularH3.SharedSpine.halfExtra._proof_1_2", "RectangularH3.SharedSpine.halfExtra._proof_1_3", "RectangularH3.SharedSpine.halfExtra._proof_1_4", "RectangularH3.SharedSpine.halfExtra._proof_1_5", "RectangularH3.SharedSpine.halfExtra._proof_1_6", "RectangularH3.SharedSpine.halfExtra"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineHalfKLabelRoster.olean" ["RectangularH3.SharedSpine.halfK_label_roster._proof_1_1", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_10", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_11", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_12", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_13", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_2", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_3", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_4", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_5", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_6", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_7", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_8", "RectangularH3.SharedSpine.halfK_label_roster._proof_1_9"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFloor.olean" ["RectangularH3.SharedSpine.halfT_pos._proof_1_1", "RectangularH3.SharedSpine.halfT_pos._proof_1_2", "RectangularH3.SharedSpine.halfT_pos._proof_1_3", "RectangularH3.SharedSpine.halfT_pos", "RectangularH3.SharedSpine.halfUniform._proof_1_1", "RectangularH3.SharedSpine.halfUniform._proof_1_2", "RectangularH3.SharedSpine.halfUniform"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineHalfKLabelRoster.olean" ["RectangularH3.SharedSpine.halfK_label_roster"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCase3aHalfwidthQReferenceRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSchubertReferencePivot.olean" ["RectangularH3.SharedSpine.Literal.actual_reference_pivots_from_kernel_frame._proof_1_1"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertGraph.olean" ["RectangularH3.SharedSpine.exists_pivot_rows"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSchubertReferencePivot.olean" ["RectangularH3.SharedSpine.Literal.actual_reference_pivots_from_kernel_frame"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSchubertGuardPolynomial.olean" ["RectangularH3.SharedSpine.Literal.actual_schubert_guard_of_physical_raw_reference._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_schubert_guard_of_physical_raw_reference._simp_1_2", "RectangularH3.SharedSpine.Literal.actual_schubert_guard_of_physical_raw_reference._simp_1_3"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.actual_normal_fixed_pivot_polynomial_frame._proof_1_1", "RectangularH3.SharedSpine.actual_normal_fixed_pivot_polynomial_frame"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSchubertGuardPolynomial.olean" ["RectangularH3.SharedSpine.Literal.actual_schubert_guard_of_physical_raw_reference"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aRawRankCeiling.olean" ["RectangularH3.SharedSpine.case3a_raw_rank_ceiling._proof_1_1", "RectangularH3.SharedSpine.case3a_raw_rank_ceiling._proof_1_2"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.rawPairNormalConstraint.eq_2", "RectangularH3.SharedSpine.rawPairNormalConstraint.eq_3"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aRawRankCeiling.olean" ["RectangularH3.SharedSpine.case3a_raw_rank_ceiling"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFixedPLiteralGuardRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalBorder.olean" ["RectangularH3.SharedSpine.Literal.actual_radical_finrank_from_literal_border._proof_1_1"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualStaticSupportRankReadback.olean" ["RectangularH3.SharedSpine.Literal.actual_static_support_restriction_rank_eq"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactCancel.olean" ["RectangularH3.SharedSpine.Literal.rawThird_cancel_iff"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalBorder.olean" ["RectangularH3.SharedSpine.Literal.actual_radical_finrank_from_literal_border"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalDimension.olean" ["RectangularH3.SharedSpine.Literal.actual_radical_image_dimension_at_border._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_radical_image_dimension_at_border._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_radical_image_dimension_at_border"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalCommonDimension.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_radical_common_dimension"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportMinorPoly.olean" ["RectangularH3.SharedSpine.Literal.actual_support_minor_polynomial_guard"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualAllLocalCommonChart.olean" ["RectangularH3.SharedSpine.Literal.actual_all_local_support_pivots_in_one_normal_chart"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOutsideMinorPolynomial.olean" ["RectangularH3.SharedSpine.Literal.actual_outside_minor_polynomial", "RectangularH3.SharedSpine.Literal.actual_outside_minor_polynomial_eval"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCommonLocalAndOutside.olean" ["RectangularH3.SharedSpine.Literal.actual_common_local_and_outside_in_normal_chart"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSelectedCase3aPoint.olean" ["RectangularH3.SharedSpine.Literal.actual_selected_case3a_schubert_point"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PlateauEndpoint.olean" ["RectangularH3.expected_pos_lt_product._proof_1_1", "RectangularH3.expected_pos_lt_product._proof_1_10", "RectangularH3.expected_pos_lt_product._proof_1_11", "RectangularH3.expected_pos_lt_product._proof_1_12", "RectangularH3.expected_pos_lt_product._proof_1_13", "RectangularH3.expected_pos_lt_product._proof_1_14", "RectangularH3.expected_pos_lt_product._proof_1_2", "RectangularH3.expected_pos_lt_product._proof_1_3", "RectangularH3.expected_pos_lt_product._proof_1_4", "RectangularH3.expected_pos_lt_product._proof_1_5", "RectangularH3.expected_pos_lt_product._proof_1_6", "RectangularH3.expected_pos_lt_product._proof_1_7", "RectangularH3.expected_pos_lt_product._proof_1_8", "RectangularH3.expected_pos_lt_product._proof_1_9", "RectangularH3.expected_pos_lt_product"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFixedPAtOriginalMaximumRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum"]
run_cmd x2ReplayCase3a031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFinalActualRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_10", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_4", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_6", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_13", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_14", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_15", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_16", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_19", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_20", "RectangularH3.SharedSpine.Literal.actual_case3a_grid._proof_1_23"]
#print axioms RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum
