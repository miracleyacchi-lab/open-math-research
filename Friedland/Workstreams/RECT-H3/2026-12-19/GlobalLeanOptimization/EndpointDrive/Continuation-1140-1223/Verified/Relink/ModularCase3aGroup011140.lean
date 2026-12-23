module
public import ModularCase3aGroup001140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a011140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualCase3aHalfwidthQReferenceRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_3", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_4", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_5", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_6", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_7", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_8", "RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference._proof_1_9"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFixedPShiftCountedRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_fixedP_Q_raw_from_original_shift_counted.match_1_2", "RectangularH3.SharedSpine.Literal.actual_fixedP_Q_raw_from_original_shift_counted.match_1_4"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineRawPairExactDualCoordinate.olean" ["RectangularH3.SharedSpine.Literal.rawPairDualCoordinate._proof_1", "RectangularH3.SharedSpine.Literal.rawPairDualCoordinate._proof_2", "RectangularH3.SharedSpine.Literal.rawPairFlatten._proof_1", "RectangularH3.SharedSpine.Literal.rawPairFlatten._proof_2", "RectangularH3.SharedSpine.Literal.rawPairFlatten._proof_3", "RectangularH3.SharedSpine.Literal.rawPairFlatten._proof_4", "RectangularH3.SharedSpine.Literal.rawPairFlatten.match_1", "RectangularH3.SharedSpine.Literal.rawPairFlatten._proof_5", "RectangularH3.SharedSpine.Literal.rawPairFlatten", "RectangularH3.SharedSpine.Literal.rawPairDualCoordinate", "RectangularH3.SharedSpine.Literal.rawPairDualCoordinate.eq_1", "RectangularH3.SharedSpine.Literal.rawPairDualCoordinate_pairing"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertRawPairPivot.olean" ["RectangularH3.SharedSpine.rawPairNormalConstraint_kernel_literal"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineRawPairExactDualCoordinate.olean" ["RectangularH3.SharedSpine.Literal.rawPairNormalConstraint_exact_dual_coordinates"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarPhysicalQReference.olean" ["RectangularH3.SharedSpine.scalar_physical_Q_reference_raw_frame"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualPhysicalQLiteralRaw.olean" ["RectangularH3.SharedSpine.Literal.physical_Q_reference_literal_raw_normal_kernel"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarRawProductRoster.olean" ["RectangularH3.SharedSpine.Literal.rectangularPairTensorEquiv._proof_1", "RectangularH3.SharedSpine.Literal.rectangularPairTensorEquiv._proof_2", "RectangularH3.SharedSpine.Literal.rectangularPairTensorEquiv", "RectangularH3.SharedSpine.Literal.rectangularPairTensorEquiv_tmul", "RectangularH3.SharedSpine.Literal.scalar_physical_product_roster_raw_readback"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalAffineMatrix.olean" ["RectangularH3.SharedSpine.ReserveY"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPEntireNormalRelink1159.olean" ["RectangularH3.SharedSpine.fixedPCovectorOfRow"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOldEq3JointRelink1159.olean" ["RectangularH3.SharedSpine.affineOldCoreCovector", "RectangularH3.SharedSpine.affineOldCoreCovector_comp_first"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPEntireNormalRelink1159.olean" ["RectangularH3.SharedSpine.fixedPCovectorOfRow_apply"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualOldEq3JointRelink1159.olean" ["RectangularH3.SharedSpine.affine_normal_eq3_supplies_scalar_joint"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalAffineMatrix.olean" ["RectangularH3.SharedSpine.fullNormalAffineFrame"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarOldGraphCoordinates.olean" ["RectangularH3.SharedSpine.scalarFullNormalGraphColumn._proof_1", "RectangularH3.SharedSpine.scalarFullNormalGraphColumn", "RectangularH3.SharedSpine.scalarFullNormalGraphColumn.eq_1"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchScalarNormal.olean" ["RectangularH3.SharedSpine.scalarMarkedFirst", "RectangularH3.SharedSpine.scalarOwnedColumn", "RectangularH3.SharedSpine.scalarRow._proof_1", "RectangularH3.SharedSpine.scalarRow", "RectangularH3.SharedSpine.scalarTangentPreRaw._proof_1", "RectangularH3.SharedSpine.scalarTangentPreRaw"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarOldGraphCoordinates.olean" ["RectangularH3.SharedSpine.scalarFullCoordinateSplit._proof_1", "RectangularH3.SharedSpine.scalarFullCoordinateSplit._proof_2", "RectangularH3.SharedSpine.scalarFullCoordinateSplit", "RectangularH3.SharedSpine.scalar_full_normal_graph_old_Q_coordinates._abel_1_4", "RectangularH3.SharedSpine.scalar_full_normal_graph_old_Q_coordinates"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarBasis.olean" ["RectangularH3.SharedSpine.scalarPhysicalCoreInclusion"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarRadials.olean" ["RectangularH3.SharedSpine.scalarPhysicalRadial", "RectangularH3.SharedSpine.scalarPhysicalRead._proof_1", "RectangularH3.SharedSpine.scalarPhysicalRead"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarCore.olean" ["RectangularH3.SharedSpine.scalarPhysicalRows._proof_1", "RectangularH3.SharedSpine.scalarPhysicalRows._proof_2", "RectangularH3.SharedSpine.scalarPhysicalRows._proof_3", "RectangularH3.SharedSpine.scalarPhysicalRows._proof_4", "RectangularH3.SharedSpine.scalarPhysicalRows._proof_5", "RectangularH3.SharedSpine.scalarPhysicalRows"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchScalarNormal.olean" ["RectangularH3.SharedSpine.scalarTangentPreRaw_marked"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarRadials.olean" ["RectangularH3.SharedSpine.scalar_physical_radial_coordinate._simp_1_4", "RectangularH3.SharedSpine.scalar_physical_radial_coordinate._simp_1_5", "RectangularH3.SharedSpine.scalar_physical_radial_coordinate.match_1_1", "RectangularH3.SharedSpine.scalar_physical_radial_coordinate"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalRadialRoster.olean" ["RectangularH3.SharedSpine.scalar_physical_disjoint"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchScalarNormal.olean" ["RectangularH3.SharedSpine.scalarRow_core"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarCore.olean" ["RectangularH3.SharedSpine.scalar_physical_rows_tmul", "RectangularH3.SharedSpine.scalar_physical_row_sum", "RectangularH3.SharedSpine.scalar_physical_read_row", "RectangularH3.SharedSpine.scalar_physical_core_recovery"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarBasis.olean" ["RectangularH3.SharedSpine.scalar_physical_exact_core.match_1_1", "RectangularH3.SharedSpine.scalar_physical_inclusion_rows", "RectangularH3.SharedSpine.scalar_physical_inclusion_quotient", "RectangularH3.SharedSpine.scalar_physical_exact_core"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchScalarNormal.olean" ["RectangularH3.SharedSpine.scalarRow_basis"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarRadials.olean" ["RectangularH3.SharedSpine.scalar_physical_radial_in_kernel._abel_1_1", "RectangularH3.SharedSpine.scalar_physical_radial_in_kernel"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarSplit.olean" ["RectangularH3.SharedSpine.scalar_physical_kernel_split"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarBasis.olean" ["RectangularH3.SharedSpine.scalar_physical_full_kernel"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalRadialRoster.olean" ["RectangularH3.SharedSpine.scalar_physical_inclusion_injective"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalScalarRadials.olean" ["RectangularH3.SharedSpine.scalar_physical_radials_independent"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpinePhysicalRadialRoster.olean" ["RectangularH3.SharedSpine.scalar_physical_roster.match_1_1", "RectangularH3.SharedSpine.scalar_physical_roster"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarPhysicalFactoredRoster.olean" ["RectangularH3.SharedSpine.scalar_physical_factored_full_roster", "RectangularH3.SharedSpine.scalar_physical_full_surjective"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLeading.olean" ["RectangularH3.SharedSpine.fullMultibatch_joint_evaluation_surj", "RectangularH3.SharedSpine.fullMultibatch_leading_three_rows._abel_1_1", "RectangularH3.SharedSpine.fullMultibatch_leading_three_rows", "RectangularH3.SharedSpine.fullMultibatch_scalar_actual_lift"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarJointCutoff.olean" ["RectangularH3.SharedSpine.scalar_full_actual_cutoff_and_cross_lifts"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchScalarNormal.olean" ["RectangularH3.SharedSpine.scalarTangentPreRaw_full_tests", "RectangularH3.SharedSpine.scalar_projected_full_tangent_readback._simp_1_3", "RectangularH3.SharedSpine.scalar_projected_full_tangent_readback", "RectangularH3.SharedSpine.scalar_full_prescribed_normal_graph"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchScalarNormalRange.olean" ["RectangularH3.SharedSpine.scalar_full_prescribed_normal_space"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarRealizesAllGraphs.olean" ["RectangularH3.SharedSpine.scalar_realizes_all_prescribed_normal_graphs._simp_1_1", "RectangularH3.SharedSpine.scalar_realizes_all_prescribed_normal_graphs"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualScalarQRawReferenceRelink1159.olean" ["RectangularH3.SharedSpine.Literal.actual_full_scalar_Q_raw_reference"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalAffineMatrix.olean" ["RectangularH3.SharedSpine.NormalFrameAffineVars"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNormalScalarCrossGuard.olean" ["RectangularH3.SharedSpine.NormalScalarCrossRows"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineAffineNormalReadback.olean" ["RectangularH3.SharedSpine.affineNormalDecodedH"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstAffineShear.olean" ["RectangularH3.SharedSpine.firstAffineFrameVar._proof_1", "RectangularH3.SharedSpine.firstAffineFrameVar"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchPosition.olean" ["RectangularH3.SharedSpine.firstBatchChangedRow._proof_1", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_1", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_2", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_3", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_4", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_5", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_6", "RectangularH3.SharedSpine.first_batch_covector_shear._proof_1", "RectangularH3.SharedSpine.firstBatchCoreChange", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_10", "RectangularH3.SharedSpine.firstBatchPrimalChange._abel_1", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_7", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_8", "RectangularH3.SharedSpine.firstBatchPrimalChange._proof_9", "RectangularH3.SharedSpine.firstBatchPrimalChange", "RectangularH3.SharedSpine.firstBatchChangedRow", "RectangularH3.SharedSpine.firstBatchPrimalChange_dual", "RectangularH3.SharedSpine.firstBatchChangedRow_pencil"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchChangedEntire.olean" ["RectangularH3.SharedSpine.firstBatch_changed_entire_pencil_frame"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.BatchCoreOutput"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPActualShiftReference.olean" ["RectangularH3.SharedSpine.batchCoreSplit._proof_1", "RectangularH3.SharedSpine.batchCoreSplit._proof_2", "RectangularH3.SharedSpine.batchCoreSplit._proof_3", "RectangularH3.SharedSpine.batchCoreSplit._proof_4", "RectangularH3.SharedSpine.batchCoreSplit._proof_5", "RectangularH3.SharedSpine.batchCoreSplit"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.batchCoreF0._proof_1", "RectangularH3.SharedSpine.batchLiteralCovector"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockFixedFirstRows.olean" ["RectangularH3.SharedSpine.shiftBlockFixedFirstRows._proof_1", "RectangularH3.SharedSpine.shiftBlockFixedFirstRows._proof_2", "RectangularH3.SharedSpine.fixedFirstLiteralFrame"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLiteral.olean" ["RectangularH3.SharedSpine.blockFp"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.batchCoreFp"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchLiteral.olean" ["RectangularH3.SharedSpine.blockF0", "RectangularH3.SharedSpine.blockWeight._proof_1", "RectangularH3.SharedSpine.blockWeight._proof_2", "RectangularH3.SharedSpine.blockWeight"]
run_cmd x2ReplayCase3a011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockTensorReadback.olean" ["RectangularH3.SharedSpine.shiftBlockTensorRows._proof_1", "RectangularH3.SharedSpine.shiftBlockTensorRows._proof_2", "RectangularH3.SharedSpine.shiftBlockBatchRows"]
#print axioms RectangularH3.SharedSpine.firstBatch_changed_entire_pencil_frame
