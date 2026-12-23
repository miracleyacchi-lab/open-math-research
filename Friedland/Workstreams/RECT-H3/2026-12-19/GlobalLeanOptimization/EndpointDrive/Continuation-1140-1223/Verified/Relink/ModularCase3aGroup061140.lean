module
public import ModularCase3aGroup051140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a061140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertIncidence.olean" ["RectangularH3.SharedSpine.chartShearEquiv._proof_2", "RectangularH3.SharedSpine.chartShearEquiv._proof_3", "RectangularH3.SharedSpine.chartShearEquiv._proof_4", "RectangularH3.SharedSpine.chartShear_mul_neg", "RectangularH3.SharedSpine.chartShearEquiv._proof_5", "RectangularH3.SharedSpine.chartShearEquiv", "RectangularH3.SharedSpine.chartShear.eq_1", "RectangularH3.SharedSpine.chartShearEquiv_inl", "RectangularH3.SharedSpine.shearNestedEquiv._proof_1", "RectangularH3.SharedSpine.frontGraphMap", "RectangularH3.SharedSpine.frontGraphMap_apply", "RectangularH3.SharedSpine.chartShearEquiv_front_range", "RectangularH3.SharedSpine.frontGraphMap_injective", "RectangularH3.SharedSpine.shearNestedEquiv", "RectangularH3.SharedSpine.shearNestedEquiv_first"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertGraph.olean" ["RectangularH3.SharedSpine.pivot_reorder._proof_1", "RectangularH3.SharedSpine.pivot_reorder", "RectangularH3.SharedSpine.pivot_reorder_inl", "RectangularH3.SharedSpine.exists_graph_frame"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertIncidence.olean" ["RectangularH3.SharedSpine.submodule_has_full_frame", "RectangularH3.SharedSpine.submodule_has_graph_chart", "RectangularH3.SharedSpine.common_chart_contains_first", "RectangularH3.SharedSpine.exists_exact_dim_subspace_below", "RectangularH3.SharedSpine.matrix_factors_of_range_le", "RectangularH3.SharedSpine.nestedFrameChart.eq_1", "RectangularH3.SharedSpine.chartShearEquiv_apply", "RectangularH3.SharedSpine.nestedFrameChart_mulVec._simp_1_1", "RectangularH3.SharedSpine.nestedFrameChart_mulVec"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertProjection.olean" ["RectangularH3.SharedSpine.product_of_contains_first", "RectangularH3.SharedSpine.product_projection_equiv._proof_1", "RectangularH3.SharedSpine.product_projection_equiv._proof_2", "RectangularH3.SharedSpine.product_projection_equiv._proof_3", "RectangularH3.SharedSpine.product_projection_equiv._proof_9", "RectangularH3.SharedSpine.product_projection_equiv._proof_10", "RectangularH3.SharedSpine.product_projection_equiv._proof_8", "RectangularH3.SharedSpine.product_projection_equiv._proof_11", "RectangularH3.SharedSpine.product_projection_equiv._proof_12", "RectangularH3.SharedSpine.product_projection_equiv._proof_4", "RectangularH3.SharedSpine.product_projection_equiv._proof_5", "RectangularH3.SharedSpine.product_projection_equiv._proof_6", "RectangularH3.SharedSpine.product_projection_equiv._proof_7", "RectangularH3.SharedSpine.product_projection_equiv", "RectangularH3.SharedSpine.projected_plane_finrank._proof_1_1", "RectangularH3.SharedSpine.projected_plane_finrank"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertIncidence.olean" ["RectangularH3.SharedSpine.quotient_chart_zero_lift", "RectangularH3.SharedSpine.simultaneous_nested_frame_cover", "RectangularH3.SharedSpine.schubert_common_incidence_polynomial"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalIncidenceUniform.olean" ["RectangularH3.SharedSpine.schubert_common_normal_incidence_uniform._proof_1_1", "RectangularH3.SharedSpine.schubert_common_normal_incidence_uniform._proof_1_2", "RectangularH3.SharedSpine.schubert_common_normal_incidence_uniform._proof_1_3", "RectangularH3.SharedSpine.schubert_common_normal_incidence_uniform"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualContactSchubertCount.olean" ["RectangularH3.SharedSpine.schubert_count_from_same_support_readback._proof_1_1", "RectangularH3.SharedSpine.schubert_count_from_same_support_readback._proof_1_2", "RectangularH3.SharedSpine.schubert_count_from_same_support_readback._proof_1_3", "RectangularH3.SharedSpine.schubert_count_from_same_support_readback._proof_1_4", "RectangularH3.SharedSpine.schubert_count_from_same_support_readback"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aSchubertAtLiteralSupportRelink1237.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_schubert_at_literal_support"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aSchubertFromFixedPMaximumRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_1", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_2", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_4", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_5", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_6", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum._proof_1_7", "RectangularH3.SharedSpine.Literal.actual_case3a_schubert_from_fixedP_maximum"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCriticalMoreLabels.olean" ["RectangularH3.SharedSpine.critical_more_labels_than_third._proof_1_1", "RectangularH3.SharedSpine.critical_more_labels_than_third._proof_1_2", "RectangularH3.SharedSpine.critical_more_labels_than_third._proof_1_3", "RectangularH3.SharedSpine.critical_more_labels_than_third._proof_1_4", "RectangularH3.SharedSpine.critical_more_labels_than_third._proof_1_5", "RectangularH3.SharedSpine.critical_more_labels_than_third"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineCase3aFinalActualRelink1159.olean" ["_private.SharedSpineCase3aFinalActualRelink1159.0.RectangularH3.SharedSpine.Literal.raw_eval_coordinate._simp_1_1", "_private.SharedSpineCase3aFinalActualRelink1159.0.RectangularH3.SharedSpine.Literal.raw_eval_coordinate", "RectangularH3.SharedSpine.Literal.actual_case3a_grid"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Case3aLocalAbstract0848Relink1159.olean" ["RectangularH3.Backwards107.case3a_local_grid_abstract_0848"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Case3aLocalStandardMinimum0925.olean" ["RectangularH3.Backwards107.case3a_local_grid_minimum_0925"]
run_cmd x2ReplayCase3a061140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Case3aValidMinimum0925.olean" ["RectangularH3.Backwards107.valid_case3a_high_split_minimum_0925"]
#print axioms RectangularH3.Backwards107.valid_case3a_high_split_minimum_0925
