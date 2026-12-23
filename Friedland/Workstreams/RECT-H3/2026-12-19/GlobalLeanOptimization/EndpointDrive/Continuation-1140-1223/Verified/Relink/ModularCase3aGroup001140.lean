module
public import ModularOfficialMixed1059
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Topology.Algebra.Polynomial
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a001140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Case3aComplexFtaMinimum0925.olean" ["_private.Case3aComplexFtaMinimum0925.0.RectangularH3.Backwards107.complex_polynomial_root_of_minimum_0925", "RectangularH3.Backwards107.case3a_complex_alg_closed_minimum_0925"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Case3aScope0848.olean" ["RectangularH3.Backwards107.halfGuard_original_iff0848._proof_1_1", "RectangularH3.Backwards107.halfGuard_original_iff0848"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiteralTangent.olean" ["RectangularH3.SharedSpine.Literal.Pair"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNormalRows.olean" ["RectangularH3.SharedSpine.Literal.RawArm"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialContact.olean" ["RectangularH3.SharedSpine.Literal.RawIndex"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactCancel.olean" ["RectangularH3.SharedSpine.Literal.Vel"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPureRadical.olean" ["RectangularH3.SharedSpine.Literal.actualRawB._proof_1", "RectangularH3.SharedSpine.Literal.actualRawB._proof_2", "RectangularH3.SharedSpine.Literal.actualRawB._proof_3", "RectangularH3.SharedSpine.Literal.actualRawB._proof_4"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiteralTangent.olean" ["RectangularH3.SharedSpine.Literal.pairD"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactCancel.olean" ["RectangularH3.SharedSpine.Literal.pairDLinear._proof_1", "RectangularH3.SharedSpine.Literal.pairDLinear._proof_2", "RectangularH3.SharedSpine.Literal.pairDLinear", "RectangularH3.SharedSpine.Literal.rawThirdEval._proof_1", "RectangularH3.SharedSpine.Literal.rawThirdEval._proof_2", "RectangularH3.SharedSpine.Literal.rawThirdEval._proof_3", "RectangularH3.SharedSpine.Literal.rawThirdEval"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPureRadical.olean" ["RectangularH3.SharedSpine.Literal.actualRawB", "RectangularH3.SharedSpine.Literal.actualRawJ._proof_1"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactCancel.olean" ["RectangularH3.SharedSpine.Literal.hessianForm._proof_1", "RectangularH3.SharedSpine.Literal.hessianForm"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPureRadical.olean" ["RectangularH3.SharedSpine.Literal.actualRawJ"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiteralTangent.olean" ["RectangularH3.SharedSpine.Literal.radial", "RectangularH3.SharedSpine.Literal.radialSpan"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialNormalFixed.olean" ["RectangularH3.SharedSpine.Literal.rawNormalCoeff._proof_1", "RectangularH3.SharedSpine.Literal.rawNormal._proof_1", "RectangularH3.SharedSpine.Literal.rawNormalCoeff._proof_2", "RectangularH3.SharedSpine.Literal.rawNormalCoeff._proof_3", "RectangularH3.SharedSpine.Literal.rawNormalCoeff", "RectangularH3.SharedSpine.Literal.rawNormal"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeJ.olean" ["RectangularH3.SharedSpine.Literal.actualRawJ_image_le_quotient_support"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aActualDefectAndSlack.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_defect_and_slack._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_defect_and_slack._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_defect_and_slack._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_defect_and_slack._proof_1_4"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCase3aDefect.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_defect_of_no_grid._simp_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_defect_of_no_grid.match_1_1"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeAnnihilator.olean" ["RectangularH3.SharedSpine.Literal.actual_raw_normal_kills_marked_pair._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_raw_normal_kills_marked_pair._simp_1_2"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualMaximalMark.olean" ["RectangularH3.SharedSpine.Literal.originalNormalMatrix.match_1", "RectangularH3.SharedSpine.Literal.originalNormalMatrix.match_3", "RectangularH3.SharedSpine.Literal.originalNormalMatrix.match_5", "RectangularH3.SharedSpine.Literal.originalNormalMatrix"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePolynomialNormalFixed.olean" ["RectangularH3.SharedSpine.Literal.rawNormal_apply"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeAnnihilator.olean" ["RectangularH3.SharedSpine.Literal.actual_raw_normal_kills_marked_pair"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineContactActualContain.olean" ["RectangularH3.SharedSpine.projectedMovingArm._proof_1", "RectangularH3.SharedSpine.projectedMovingArm._proof_2", "RectangularH3.SharedSpine.projectedMovingArm._proof_3", "RectangularH3.SharedSpine.projectedMovingArm._proof_4", "RectangularH3.SharedSpine.projectedMovingArm", "RectangularH3.SharedSpine.projectedMovingArm_apply"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualNativeAnnihilator.olean" ["RectangularH3.SharedSpine.Literal.actual_native_curry_annihilates_projected_arms"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRawNormalTensor.olean" ["RectangularH3.SharedSpine.Literal.actual_raw_normal_kills_radials._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_raw_normal_kills_radials._simp_1_2", "RectangularH3.SharedSpine.Literal.actual_raw_normal_kills_radials", "RectangularH3.SharedSpine.Literal.actual_raw_normal_tensor_quotient._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_raw_normal_tensor_quotient"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCase3aDefect.olean" ["RectangularH3.SharedSpine.Literal.grid_of_original_normal_ker_bot", "RectangularH3.SharedSpine.Literal.actual_case3a_defect_of_no_grid"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aActualDefectAndSlack.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_defect_and_slack"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualAllPairRankGuard.olean" ["RectangularH3.SharedSpine.Literal.actual_all_pair_dimensions_guard._simp_1_1", "RectangularH3.SharedSpine.Literal.actual_all_pair_dimensions_guard._simp_1_2", "RectangularH3.SharedSpine.Literal.actual_all_pair_dimensions_guard._simp_1_3"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNativeNormalReverse.olean" ["RectangularH3.SharedSpine.Literal.rawPairZeroChart._proof_1", "RectangularH3.SharedSpine.Literal.rawPairZeroChart"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.MarkPairArm", "RectangularH3.SharedSpine.rawPairNormalConstraint.match_1", "RectangularH3.SharedSpine.rawPairNormalConstraint"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPairAndRadialDimension.olean" ["RectangularH3.SharedSpine.Literal.actual_pair_and_radial_dimension_of_literal_rank._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_pair_and_radial_dimension_of_literal_rank.match_1_1"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineLiteralTangent.olean" ["RectangularH3.SharedSpine.Literal.chartVelocity", "RectangularH3.SharedSpine.Literal.chartVelocity_pivot", "RectangularH3.SharedSpine.Literal.pairD_chart_add_radial", "RectangularH3.SharedSpine.Literal.projected_pair_tangent_iff"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPairAndRadialDimension.olean" ["RectangularH3.SharedSpine.Literal.actual_pair_and_radial_dimension_of_literal_rank"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.rawPairNormalConstraint_map", "RectangularH3.SharedSpine.rawPairNormalConstraint.eq_1"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairRankGuard.olean" ["RectangularH3.SharedSpine.rawPairNormalConstraint_rank_le._abel_1_1", "RectangularH3.SharedSpine.rawPairNormalConstraint_rank_le._abel_1_2", "RectangularH3.SharedSpine.rawPairNormalConstraint_rank_le"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualAllPairRankGuard.olean" ["RectangularH3.SharedSpine.Literal.actual_all_pair_dimensions_guard"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCommonRadicalGuard.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_common_radical_guard._simp_1_1"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFreeNormalPoly.olean" ["RectangularH3.SharedSpine.Literal.actual_free_normal_lift_raw_eval", "RectangularH3.SharedSpine.Literal.actual_free_normal_polynomial", "RectangularH3.SharedSpine.Literal.actual_free_normal_polynomial_eval"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualMatrixCoordinatePivot.olean" ["RectangularH3.SharedSpine.Literal.actual_matrix_rank_coordinate_pivot"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOriginalNormalMvChart.olean" ["RectangularH3.SharedSpine.Literal.originalNormalMvMatrix.match_1", "RectangularH3.SharedSpine.Literal.originalNormalMvMatrix.match_3", "RectangularH3.SharedSpine.Literal.originalNormalMvMatrix.match_5", "RectangularH3.SharedSpine.Literal.originalNormalMvMatrix", "RectangularH3.SharedSpine.Literal.actual_original_normal_polynomial_chart._proof_1_1", "RectangularH3.SharedSpine.Literal.originalNormalMvMatrix_eval"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePivotSection.olean" ["RectangularH3.SharedSpine.bordered_adjugate_relation", "RectangularH3.SharedSpine.all_bordered_adjugate_relation"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.pivotKernelFrame", "RectangularH3.SharedSpine.pivotKernelFrame_mulVec"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePivotSection.olean" ["RectangularH3.SharedSpine.pivot_kernel_section"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePivotSectionBase.olean" ["RectangularH3.SharedSpine.pivot_section_reads_base"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.pivotKernelFrame_has_exact_range", "RectangularH3.SharedSpine.pivotKernelFrame_map"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOriginalNormalMvChart.olean" ["RectangularH3.SharedSpine.Literal.actual_original_normal_polynomial_chart"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportMinorPoly.olean" ["RectangularH3.SharedSpine.Literal.actual_support_restrict_poly"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalBorderPoly.olean" ["RectangularH3.SharedSpine.Literal.actual_radical_border_poly"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportCurvesFromMax.olean" ["RectangularH3.SharedSpine.Literal.actual_static_support_restriction"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualSupportMinorPoly.olean" ["RectangularH3.SharedSpine.Literal.actual_support_restrict_poly_eval"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalBorder.olean" ["RectangularH3.SharedSpine.Literal.literalBorderHessian._proof_1", "RectangularH3.SharedSpine.Literal.literalBorderHessian._proof_2", "RectangularH3.SharedSpine.Literal.literalBorderHessian._proof_3", "RectangularH3.SharedSpine.Literal.literalBorderHessian._proof_4", "RectangularH3.SharedSpine.Literal.literalBorderHessian", "RectangularH3.SharedSpine.Literal.literalRadicalBorder._proof_1", "RectangularH3.SharedSpine.Literal.literalRadicalBorder._proof_2", "RectangularH3.SharedSpine.Literal.literalRadicalBorder._proof_3", "RectangularH3.SharedSpine.Literal.literalRadicalBorder"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualRadicalBorderPoly.olean" ["RectangularH3.SharedSpine.Literal.actual_radical_border_poly_rank"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualLocalSupportRankSymmetry.olean" ["RectangularH3.SharedSpine.Literal.actual_support_mark_permutation"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCommonRadicalGuard.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_common_radical_guard"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFixedPAtOriginalMaximumRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum._proof_1_3"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFloor.olean" ["RectangularH3.SharedSpine.halfCap", "RectangularH3.SharedSpine.halfT", "RectangularH3.SharedSpine.halfK"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFixedPAtOriginalMaximumRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum._proof_1_4", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_at_original_normal_maximum._proof_1_5"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFixedPLiteralGuardRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_4", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_5", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_6", "RectangularH3.SharedSpine.Literal.actual_case3a_fixedP_literal_guard._proof_1_7"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineAllBatchesRelink1159.olean" ["RectangularH3.SharedSpine.ActualBatchLabels"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.BatchCoreInput"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstAffineShear.olean" ["RectangularH3.SharedSpine.FirstAffineRows"]
run_cmd x2ReplayCase3a001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCase3aHalfwidthQReferenceRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_10", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_11", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_12", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_13", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_14", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_2"]
#print axioms RectangularH3.SharedSpine.Literal.actual_case3a_common_radical_guard
