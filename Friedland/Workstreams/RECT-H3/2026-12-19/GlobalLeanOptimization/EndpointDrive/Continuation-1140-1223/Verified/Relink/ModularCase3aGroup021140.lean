module
public import ModularCase3aGroup011140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayCase3a021140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockFixedFirstRows.olean" ["RectangularH3.SharedSpine.shiftBlockFixedFirstRows"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.batchCoreF0"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPActualShiftReference.olean" ["RectangularH3.SharedSpine.batchCoreSplit_F0"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.batch_core_single_pencil"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockPencil1616.olean" ["RectangularH3.SharedSpine.shiftBlock_pencil_annihilator._simp_1_1", "RectangularH3.SharedSpine.shiftBlock_pencil_annihilator"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFullMultibatchPencil.olean" ["RectangularH3.SharedSpine.batch_first_pencil_annihilator_exact"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockFixedFirstRows.olean" ["RectangularH3.SharedSpine.shiftBlock_fixed_first_pencil_entire"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualFirstQEntireRelink1159.olean" ["RectangularH3.SharedSpine.actual_first_Q_columns_entire"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineActualScalarRosterCard.olean" ["RectangularH3.SharedSpine.actual_scalar_core_roster_card._proof_1_1", "RectangularH3.SharedSpine.actual_scalar_core_roster_card"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineAffineNormalReadback.olean" ["RectangularH3.SharedSpine.affineNormalDecodedN", "RectangularH3.SharedSpine.affineNormalDecodedTail"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarOldColumnsSplitRelink1159.olean" ["RectangularH3.SharedSpine.affine_scalar_old_columns_split"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchPosition.olean" ["RectangularH3.SharedSpine.firstBatchChangedRow_preserves_F0"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstScalarCoreRosterShear.olean" ["RectangularH3.SharedSpine.first_scalar_core_roster_shear"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPLiteralVander1616.olean" ["RectangularH3.SharedSpine.batch_literal_vandermonde_coefficients1616"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedFirstLiteralCoordinate1616.olean" ["RectangularH3.SharedSpine.fixed_first_literal_coordinate1616"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineShiftBlockFirstRestricted.olean" ["RectangularH3.SharedSpine.fixed_first_literal_restrictions_independent"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineAllBatchesRelink1159.olean" ["RectangularH3.SharedSpine.ActualBatchCoreRows"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAdmissibleCenterRelink1159.olean" ["RectangularH3.SharedSpine.fixedPBatchPencil", "RectangularH3.SharedSpine.fixedPDirectnessMatrix.match_1", "RectangularH3.SharedSpine.fixedPDirectnessMatrix"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPCoordinateReadbackRelink1159.olean" ["RectangularH3.SharedSpine.fixedPBatchPencil_mulVec_components"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPActualPencil.olean" ["RectangularH3.SharedSpine.fixedP_prescribed_entire_pencil._proof_1_1", "RectangularH3.SharedSpine.fixedP_prescribed_entire_pencil"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPEntireNormalRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_same_chart_entire_normal"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineAllBatchesRelink1159.olean" ["RectangularH3.SharedSpine.normalAffineBatchTheta", "RectangularH3.SharedSpine.normalAffineBatchZ"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstAffinePhysical.olean" ["RectangularH3.SharedSpine.firstAffine_physical_shear_Q_safe.match_1_1"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchQSafe.olean" ["RectangularH3.SharedSpine.first_batch_actual_shear_qsafe._simp_1_1"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchPosition.olean" ["RectangularH3.SharedSpine.first_batch_covector_position._proof_1_1", "RectangularH3.SharedSpine.first_batch_covector_position"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchQSafe.olean" ["RectangularH3.SharedSpine.first_batch_actual_shear_qsafe"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstAffineShear.olean" ["RectangularH3.SharedSpine.firstAffine_shear_Q_safe"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstBatchActualP.olean" ["RectangularH3.SharedSpine.firstBatch_changed_sameP", "RectangularH3.SharedSpine.firstBatch_changed_P_onto"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFirstAffinePhysical.olean" ["RectangularH3.SharedSpine.firstAffine_physical_shear_Q_safe"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPLiteralCoordinate1616.olean" ["RectangularH3.SharedSpine.batchLiteralCovector_sum_coordinate1616"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPLiteralDirectness.olean" ["RectangularH3.SharedSpine.batch_literal_projected_annihilators_direct"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPPhysicalReference.olean" ["RectangularH3.SharedSpine.fixedP_reference_domain_change._proof_1_1", "RectangularH3.SharedSpine.fixedP_reference_split", "RectangularH3.SharedSpine.fixedP_reference_domain_change"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPFamilyTransport.olean" ["RectangularH3.SharedSpine.fixedP_reference_transport_entire_family"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPActualPencil.olean" ["RectangularH3.SharedSpine.shiftBlock_full_domain_rank._proof_1_1", "RectangularH3.SharedSpine.shiftBlock_full_domain_rank"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPActualShiftReference.olean" ["RectangularH3.SharedSpine.fixedP_actual_shift_reference"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAdmissibleCenterRelink1159.olean" ["RectangularH3.SharedSpine.fixedPDirectnessMatrix_injective_iff.match_1_1", "RectangularH3.SharedSpine.fixedPDirectnessMatrix_own", "RectangularH3.SharedSpine.fixedPDirectnessMatrix_restrict", "RectangularH3.SharedSpine.fixedPDirectnessMatrix_injective_iff"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPCoordinateReadbackRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_reference_coordinate_readback._simp_1_1", "RectangularH3.SharedSpine.fixedP_reference_coordinate_readback"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPShiftMatrixReferenceRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_actual_shift_matrix_reference"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPDirectnessReindexRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_directness_reindex"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPShiftLengths.olean" ["RectangularH3.SharedSpine.fixedP_literal_lengths_and_core._proof_1_1", "RectangularH3.SharedSpine.fixedP_literal_lengths_and_core._proof_1_3", "RectangularH3.SharedSpine.fixedP_literal_lengths_and_core._simp_1_2", "RectangularH3.SharedSpine.fixedP_literal_lengths_and_core"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineFreeze.olean" ["RectangularH3.SharedSpine.normalAffineLaterVariable._sparseCasesOn_1", "RectangularH3.SharedSpine.normalAffineLaterVariable._sparseCasesOn_2", "RectangularH3.SharedSpine.normalAffineLaterVariable.match_1", "RectangularH3.SharedSpine.normalAffineLaterVariable", "RectangularH3.SharedSpine.normalAffineLaterVariableDecidable", "RectangularH3.SharedSpine.normalAffineFreezeQ", "RectangularH3.SharedSpine.normalAffineFreezeQ.eq_1", "RectangularH3.SharedSpine.normalAffineFrozenAssignment", "RectangularH3.SharedSpine.normalAffineFreezeQ_eval", "RectangularH3.SharedSpine.normalAffineFreezeQ_ne_zero", "RectangularH3.SharedSpine.normalAffineFrozenAssignment_laterH"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAdmissibleCenterRelink1159.olean" ["RectangularH3.SharedSpine.fixedPBatchPencil_map", "RectangularH3.SharedSpine.fixedPDirectnessMatrix_map", "RectangularH3.SharedSpine.fixedP_guard_of_literal_injective"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSylvesterLight1159.olean" ["RectangularH3.SharedSpine.lightSylvester1159"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPSpectrumLight1159.olean" ["RectangularH3.SharedSpine.matrixSpectrumGuardLight1159", "RectangularH3.SharedSpine.shiftSpectrumGuardLight1159"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSylvesterLight1159.olean" ["RectangularH3.SharedSpine.lightSylvester_det_ne_zero_iff1159._proof_1_1", "RectangularH3.SharedSpine.lightSylvester_det_ne_zero_iff1159._proof_1_2", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap._simp_1", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap._proof_1", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap._proof_2", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap._proof_3", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap._proof_4", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap._proof_5", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMap", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSylMatrix", "_private.SharedSpineSylvesterLight1159.0.RectangularH3.SharedSpine.lightSyl_zero_iff", "RectangularH3.SharedSpine.lightSylvester_det_ne_zero_iff1159", "RectangularH3.SharedSpine.lightSylvester_map1159"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPSpectrumLight1159.olean" ["RectangularH3.SharedSpine.matrixSpectrumGuardLight_eval1159", "RectangularH3.SharedSpine.matrixSpectrumGuardLight_ne_zero_iff1159", "RectangularH3.SharedSpine.shiftSpectrumGuardLight1159.eq_1", "RectangularH3.SharedSpine.shiftSpectrumGuardLight_ne_zero_iff1159", "RectangularH3.SharedSpine.fixedP_simultaneous_simple_spectrum_light1159"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAdmissibleCenterRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_admissible_center"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPCenterFramesRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_center_frames._proof_1_1", "RectangularH3.SharedSpine.fixedP_center_frames.match_1_2"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPNormalizedSection.olean" ["RectangularH3.SharedSpine.fixedP_pivot_normalized"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPCenterFramesRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_center_frames"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPNumeratorDescentRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_descend_admissible_numerator._simp_1_1"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPEigenbasisLight1159.olean" ["RectangularH3.SharedSpine.fixedP_simple_shift_eigenbasis_light1159"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPNumeratorDescentRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_descend_admissible_numerator"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPSection.olean" ["RectangularH3.SharedSpine.fixedPSectionNumerator", "RectangularH3.SharedSpine.fixedPSectionNumerator.eq_1", "RectangularH3.SharedSpine.fixedP_prescription_at_actual_reference._abel_1_2", "RectangularH3.SharedSpine.fixedP_prescription_at_actual_reference", "RectangularH3.SharedSpine.fixedP_prescription_on_original_rows._abel_1_2", "RectangularH3.SharedSpine.fixedP_prescription_on_original_rows"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPNormalizedSection.olean" ["RectangularH3.SharedSpine.fixedP_prescription_divide"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPSectionEvaluation.olean" ["RectangularH3.SharedSpine.fixedP_section_eval_coefficients"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPSectionGuardRelink1159.olean" ["RectangularH3.SharedSpine.fixedP_section_admissible_guard"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineAllBatchesRelink1159.olean" ["RectangularH3.SharedSpine.normalAffineBatch_prescribe_center", "RectangularH3.SharedSpine.normalAffine_sameP_Q_safe_all_batches"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineAfterShiftRelink1159.olean" ["RectangularH3.SharedSpine.normalAffine_actual_fixedP_after_shift"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineFixedPAffineSeparatedRelink1159.olean" ["RectangularH3.SharedSpine.normalAffine_original_first_and_all_later_Q_separated"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalAffineMatrix.olean" ["RectangularH3.SharedSpine.fullNormalAffinePolynomial"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineAffineNormalReadback.olean" ["RectangularH3.SharedSpine.fullNormalAffinePolynomial_eval_at_original", "RectangularH3.SharedSpine.actual_affine_readback_schubert_Q"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertScalarReserveChart.olean" ["RectangularH3.SharedSpine.prescribed_normal_scalar_reserves._proof_1_1", "RectangularH3.SharedSpine.scalar_reserve_independent._proof_1_1", "RectangularH3.SharedSpine.scalar_reserve_independent", "RectangularH3.SharedSpine.prescribed_normal_scalar_reserves", "RectangularH3.SharedSpine.prescribed_normal_scalar_chart", "RectangularH3.SharedSpine.prescribed_full_normal_affine_chart"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertScalarReserveFixedChart.olean" ["RectangularH3.SharedSpine.prescribed_full_normal_fixed_affine_chart._proof_1_1", "RectangularH3.SharedSpine.prescribed_full_normal_fixed_affine_chart"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineSchubertNormalAffineMatrix.olean" ["RectangularH3.SharedSpine.fullNormalAffineFrame_surjective", "RectangularH3.SharedSpine.full_normal_Q_pullback_nonzero.match_1_3", "RectangularH3.SharedSpine.full_normal_Q_pullback_nonzero"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNormalScalarCrossGuard.olean" ["RectangularH3.SharedSpine.scalarCrossOriginalIndex", "RectangularH3.SharedSpine.normalScalarCrossGuard", "RectangularH3.SharedSpine.scalarCrossOriginalIndex_injective", "RectangularH3.SharedSpine.normalScalarCrossGuard_ne_zero", "RectangularH3.SharedSpine.normalScalarCrossGuard_reads_direct"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNormalAffineSchubertH3.olean" ["RectangularH3.SharedSpine.normalAffine_schubert_and_scalar_directness"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineNormalAffineGenuineSchubertSeparatedRelink1159.olean" ["RectangularH3.SharedSpine.normalAffine_original_Q_schubert_realized_separated"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineOriginalEq3DirectInputRelink1159.olean" ["RectangularH3.SharedSpine.own_restriction_from_original_cross"]
run_cmd x2ReplayCase3a021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SharedSpineScalarAppendEigen.olean" ["RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_1", "RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_2", "RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_3", "RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_4", "RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_5", "RectangularH3.SharedSpine.scalarFirstLaterSplit.match_1", "RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_6", "RectangularH3.SharedSpine.scalarFirstLaterSplit._proof_7"]
#print axioms RectangularH3.SharedSpine.own_restriction_from_original_cross
