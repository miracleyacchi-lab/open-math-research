module
public import ModularHigherGroup011140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayHigher021140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualAnchoredFibre1159Relink1300.olean" ["RectangularH3.LowDeficit.higher_actual_anchored_fibre1159._abel_1_4", "RectangularH3.LowDeficit.higher_actual_anchored_fibre1159.match_1_1"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualEdgeAffineTableRelink1300.olean" ["RectangularH3.LowDeficit.higher_actual_affine_edge_open._abel_1_4", "RectangularH3.LowDeficit.higher_actual_affine_edge_open.match_1_1"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualEdgeCommonOpenRelink1300.olean" ["RectangularH3.LowDeficit.higher_actual_edge_common_open"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualEdgeAffineTableRelink1300.olean" ["RectangularH3.LowDeficit.higher_actual_affine_edge_open"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0WholeRecordObstructionRelink1300.olean" ["RectangularH3.LowDeficit.higher_t0_whole_record_specialize"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherT0CoreScalarFibre1159Relink1300.olean" ["RectangularH3.LowDeficit.higher_t0_core_scalar_fibre1159"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualAnchoredFibre1159Relink1300.olean" ["RectangularH3.LowDeficit.higher_actual_anchored_fibre1159"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSamePPolynomial1624Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_anchored_original_test1624.match_1", "RectangularH3.LowDeficit.higher_actual_anchored_original_test1624.match_3", "RectangularH3.LowDeficit.higher_actual_same_p_polynomial_eval1624"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherFixedGaugeRetainedPullback1600.olean" ["RectangularH3.LowDeficit.higher_fixed_gauge_retained_pullback1600.match_1", "RectangularH3.LowDeficit.higher_fixed_gauge_retained_pullback1600.match_1_1", "RectangularH3.LowDeficit.higher_fixed_gauge_retained_pullback1600.match_3", "RectangularH3.LowDeficit.higher_fixed_gauge_retained_pullback1600"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSamePPolynomial1624Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_anchored_original_test1624"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualPhysicalAnchor1624Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_physical_anchor1624.match_1", "RectangularH3.LowDeficit.higher_actual_physical_anchor1624.match_1_1", "RectangularH3.LowDeficit.higher_actual_physical_anchor1624.match_1_3", "RectangularH3.LowDeficit.higher_actual_physical_anchor1624.match_3", "RectangularH3.LowDeficit.higher_actual_physical_anchor1624"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherT0SlotReadback0925Relink1328.olean" ["_private.HigherT0SlotReadback0925Relink1328.0.RectangularH3.LowDeficit.t0_row_basis_eval", "RectangularH3.LowDeficit.higher_t0_slot_lead_exact"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualPreservedLead1732Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_preserved_lead1732"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualInitialCoreLabels1226Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_initial_core_labels1226._simp_1_1"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCoreExtension.olean" ["RectangularH3.LowDeficit.higher_extend_actual_projection"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherInitialPureCore.olean" ["RectangularH3.LowDeficit.higher_initial_core_surjective", "RectangularH3.LowDeficit.higher_initial_pure_kernel_iff"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCoreExtension.olean" ["RectangularH3.LowDeficit.higher_initial_actual_core"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualInitialCoreLabels1226Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_initial_core_labels1226"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualPrivateSplit1422.olean" ["RectangularH3.LowDeficit.higher_actual_private_split1422"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualThirdOwnerInitial1445Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_third_owner_initial1445"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualThreeOwnerCore1732Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_three_owner_core1732._simp_1_1", "RectangularH3.LowDeficit.higher_actual_three_owner_core1732"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherPrivateCoreFixedProjection1104.olean" ["RectangularH3.LowDeficit.higher_private_core_fixed_projection1104._proof_1_1", "RectangularH3.LowDeficit.higher_private_core_fixed_projection1104"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualPrivateQuotient1422.olean" ["RectangularH3.LowDeficit.higher_actual_private_quotient1422", "RectangularH3.LowDeficit.higher_actual_private_third_disjoint1422._simp_1_1", "RectangularH3.LowDeficit.higher_actual_private_third_disjoint1422"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherFixedPFromSelectedRecord1422.olean" ["RectangularH3.LowDeficit.higher_fixed_p_from_selected_record1422"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherOriginalCoreFromRetained1732Relink1328.olean" ["RectangularH3.LowDeficit.higher_original_core_from_retained1732.match_1", "RectangularH3.LowDeficit.higher_original_core_from_retained1732.match_3", "RectangularH3.LowDeficit.higher_original_core_from_retained1732"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedNormalTarget1139.olean" ["RectangularH3.LowDeficit.higher_retained_prescribed_normal_target1139._proof_1_1", "RectangularH3.LowDeficit.higher_retained_prescribed_normal_target1139._proof_1_2", "RectangularH3.LowDeficit.higher_retained_prescribed_normal_target1139._proof_1_3"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedSharedVectors1104.olean" ["RectangularH3.LowDeficit.higher_retained_shared_vectors1104.match_1_1", "RectangularH3.LowDeficit.higher_retained_shared_vectors1104.match_1_3", "_private.HigherRetainedSharedVectors1104.0.RectangularH3.LowDeficit.higher_mem_two_outside1104", "RectangularH3.LowDeficit.higher_retained_shared_vectors1104"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedPrescribedPlanes1139.olean" ["_private.HigherRetainedPrescribedPlanes1139.0.RectangularH3.LowDeficit.higher_complete_private_slots1139._proof_1_1", "_private.HigherRetainedPrescribedPlanes1139.0.RectangularH3.LowDeficit.higher_complete_private_slots1139", "_private.HigherRetainedPrescribedPlanes1139.0.RectangularH3.LowDeficit.higher_incident_cross_card1139", "RectangularH3.LowDeficit.higher_retained_record_prescribed_planes1139"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedNormalTarget1139.olean" ["RectangularH3.LowDeficit.higher_retained_prescribed_normal_target1139"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedSchubertPolynomial1139.olean" ["RectangularH3.LowDeficit.higher_retained_schubert_polynomial1139._proof_1_1", "RectangularH3.LowDeficit.higher_retained_schubert_polynomial1139._simp_1_2", "RectangularH3.LowDeficit.higher_retained_schubert_polynomial1139._simp_1_3", "RectangularH3.LowDeficit.higher_retained_schubert_polynomial1139._simp_1_4", "_private.HigherRetainedSchubertPolynomial1139.0.RectangularH3.LowDeficit.higher_kernel_frame_reindex1139", "RectangularH3.LowDeficit.higher_retained_schubert_polynomial1139"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedSchubertReach1139.olean" ["RectangularH3.LowDeficit.higher_retained_schubert_reach1139._proof_1_1", "_private.HigherRetainedSchubertReach1139.0.RectangularH3.LowDeficit.higher_full_normal_frames_hit1139._simp_1_4", "_private.HigherRetainedSchubertReach1139.0.RectangularH3.LowDeficit.higher_full_normal_frames_hit1139._simp_1_5", "_private.HigherRetainedSchubertReach1139.0.RectangularH3.LowDeficit.higher_full_normal_frames_hit1139._simp_1_6", "_private.HigherRetainedSchubertReach1139.0.RectangularH3.LowDeficit.higher_full_normal_frames_hit1139.match_1_1", "_private.HigherRetainedSchubertReach1139.0.RectangularH3.LowDeficit.higher_full_normal_frames_hit1139", "RectangularH3.LowDeficit.higher_retained_schubert_reach1139"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0RawOpen1759Light1828Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_t0_raw_open1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRawGSType1352.olean" ["RectangularH3.LowDeficit.HigherActualRawGS1732.casesOn"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualNativeSamePoint1759Split1352.olean" ["RectangularH3.SharedSpine.Literal.higher_actual_native_same_point1759._proof_1_1", "RectangularH3.SharedSpine.Literal.higher_actual_native_same_point1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualPositiveSupport1828.olean" ["RectangularH3.SharedSpine.Literal.higher_actual_positive_support1828._proof_1_1", "RectangularH3.SharedSpine.Literal.higher_actual_positive_support1828.match_1_2", "_private.HigherActualPositiveSupport1828.0.RectangularH3.SharedSpine.Literal.raw_eval_coordinate._simp_1_1", "_private.HigherActualPositiveSupport1828.0.RectangularH3.SharedSpine.Literal.raw_eval_coordinate", "RectangularH3.SharedSpine.Literal.higher_actual_positive_support1828"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSchubertFromRawOpen1759Split1352.olean" ["RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759._proof_1_1", "RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759._proof_1_2", "RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759._proof_1_3", "RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759._proof_1_4", "RectangularH3.SharedSpine.Literal.higher_actual_schubert_from_raw_open1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherStaticGridOfRawOpen1759Split1352.olean" ["RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_1", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_2", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_3", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_4", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_10", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_11", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_14", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_15", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_18", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_19", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_20", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_21", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_22", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_23", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_5", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_6", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_7", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_8", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759._proof_1_9", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759.match_1_12", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759.match_1_16", "RectangularH3.SharedSpine.Literal.higher_static_grid_of_actual_raw_open1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0Grid1759Light1828Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_t0_grid1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualWideSqrtInputs1828.olean" ["RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_1", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_2", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_3", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_4", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_5", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_6", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_7", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_8", "RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828._proof_1_9"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherSqrtCoreBudget1759.olean" ["RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_1", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_10", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_2", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_3", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_4", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_5", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_6", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_7", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_8", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759._proof_1_9", "RectangularH3.LowDeficit.higher_sqrt_core_budget1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherSqrtProperSupport1015.olean" ["RectangularH3.LowDeficit.higher_sqrt_forces_proper_support1015"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherSqrtStaticFormula4Excluded1031.olean" ["RectangularH3.LowDeficit.higher_sqrt_static_formula4_excluded1031"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualWideSqrtInputs1828.olean" ["RectangularH3.LowDeficit.higher_actual_wide_sqrt_inputs1828"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualWideSqrtGridNarrow1828Light1828Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_wide_sqrt_grid1759"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherWideSqrtScope1828Thin1419.olean" ["RectangularH3.Backwards107.higher_wide_sqrt_hit_grid1828"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/OfficialAfterHigherWideSqrt1854.olean" ["RectangularH3.Backwards107.valid_higher_wide_sqrt_1828"]
run_cmd x2ReplayHigher021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/OfficialAfterHigherStaticBudget2018.olean" ["RectangularH3.Backwards107.valid_higher_static_budget_2018"]
#print axioms RectangularH3.Backwards107.valid_higher_static_budget_2018
