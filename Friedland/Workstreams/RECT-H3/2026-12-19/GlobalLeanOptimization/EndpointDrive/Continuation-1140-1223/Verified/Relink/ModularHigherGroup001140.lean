module
public import ModularCase3aCut1140
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayHigher001140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRawGSType1352.olean" ["RectangularH3.LowDeficit.HigherActualRawGS1732"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0Grid1759Light1828Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_t0_grid1759._proof_1_1", "RectangularH3.LowDeficit.higher_actual_t0_grid1759._proof_1_2", "RectangularH3.LowDeficit.higher_actual_t0_grid1759._proof_1_3", "RectangularH3.LowDeficit.higher_actual_t0_grid1759._proof_1_4", "RectangularH3.LowDeficit.higher_actual_t0_grid1759._proof_1_5"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreThirdMarkedRecordRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.thirdPureRow"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRetainedRecordCharge0959.olean" ["RectangularH3.LowDeficit.HigherCrossCell", "RectangularH3.LowDeficit.HigherRetainedRecordCells"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRawRetainedChartGuard1353.olean" ["RectangularH3.LowDeficit.HigherCellAtom"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedPrescribedPlanes1139.olean" ["RectangularH3.LowDeficit.HigherIncidentCross"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherOriginalCoreFromRetained1732Relink1328.olean" ["RectangularH3.LowDeficit.HigherMarkedOwners1732"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherFixedGaugeRetainedPullback1600.olean" ["RectangularH3.LowDeficit.HigherScalarCell1600"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOriginalMarks1732Relink1328.olean" ["RectangularH3.LowDeficit.higherActualOriginalMarks1732.match_1"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOwnerIteration1312Relink1328.olean" ["RectangularH3.LowDeficit.higherOwnerRows.match_1", "RectangularH3.LowDeficit.higherOwnerRows._f", "RectangularH3.LowDeficit.higherOwnerRows"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOriginalMarks1732Relink1328.olean" ["RectangularH3.LowDeficit.higherActualOriginalMarks1732._f", "RectangularH3.LowDeficit.higherActualOriginalMarks1732"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOwnerIteration1312Relink1328.olean" ["RectangularH3.LowDeficit.higherOwnerRowsDecidableEq._aux_1", "RectangularH3.LowDeficit.higherOwnerRowsDecidableEq", "RectangularH3.LowDeficit.higherOwnerRowsFintype._aux_1", "RectangularH3.LowDeficit.higherOwnerRowsFintype._proof_3", "RectangularH3.LowDeficit.higherOwnerRowsFintype"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarOwnerRename1759.olean" ["_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759._proof_1", "_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759._proof_2", "_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759._proof_3", "_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759._proof_4", "_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759._proof_5", "_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759._proof_6", "_private.HigherActualScalarOwnerRename1759.0.RectangularH3.LowDeficit.crossEquiv1759", "RectangularH3.LowDeficit.higherRetainedOwnerRename1759", "RectangularH3.LowDeficit.higherRetainedOwnerRename_symm1759"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedPrescribedPlanes1139.olean" ["RectangularH3.LowDeficit.higherRetainedIncidentCell"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedNormalTarget1139.olean" ["RectangularH3.LowDeficit.higherRetainedRows"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0JoinedKernelRelink1300.olean" ["RectangularH3.LowDeficit.higherRowSum._proof_1", "RectangularH3.LowDeficit.higherRowSum"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarOwnerRename1759.olean" ["RectangularH3.LowDeficit.higherScalarOwnerRename1759"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherT0FixedCoreSlotHit0925Relink1300.olean" ["RectangularH3.LowDeficit.higherT0PhysicalSlotLead"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCoreFibreNormalized1732Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732.match_1", "RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732.match_1_1", "RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732.match_1_3", "RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732.match_3", "RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732.match_5"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0JoinedKernelRelink1300.olean" ["RectangularH3.LowDeficit.higher_t0_quotient"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedQuotientOnto1552Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_joined_quotient_onto1552"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreThirdMarkedRecordRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.thirdPureRow_zero"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOwnerNormalization1703Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_normalized_owner_basis1703._simp_1_1", "RectangularH3.LowDeficit.higher_actual_normalized_owner_basis1703"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreGenuineSlotPrescriptionRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.slotPrescriptionPolynomial.match_1", "RectangularH3.FiveCorePoles.Cotangent.slotPrescriptionPolynomial"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualHeightSlotsRelink1300.olean" ["RectangularH3.LowDeficit.higherReserveSlotValue.match_1", "RectangularH3.LowDeficit.higherReserveVariable", "RectangularH3.LowDeficit.higherReserveSlotValue"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0JoinedKernelRelink1300.olean" ["RectangularH3.LowDeficit.higherRowSum_pure"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSpareLoad1522Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_spare_load1522"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualAllSpareCore1522Relink1328.olean" ["RectangularH3.LowDeficit.actualSpareKeep.match_1", "RectangularH3.LowDeficit.actualSpareRows.match_1", "RectangularH3.LowDeficit.actualSpareRows._f", "RectangularH3.LowDeficit.actualSpareRows", "RectangularH3.LowDeficit.actualSpareKeep._f", "RectangularH3.LowDeficit.actualSpareKeep", "RectangularH3.LowDeficit.actualSpareLabel.match_1", "RectangularH3.LowDeficit.actualSpareLabel._f", "RectangularH3.LowDeficit.actualSpareLabel", "RectangularH3.LowDeficit.actualSpareRowsFintype._aux_1", "RectangularH3.LowDeficit.actualSpareRowsFintype._proof_3", "RectangularH3.LowDeficit.actualSpareRowsFintype", "RectangularH3.LowDeficit.actualSpareLabel_castSucc", "RectangularH3.LowDeficit.actualSpareLabel_last", "RectangularH3.LowDeficit.actualSpareRowsDecidableEq._aux_1", "RectangularH3.LowDeficit.actualSpareRowsDecidableEq"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0JoinedKernelRelink1300.olean" ["RectangularH3.LowDeficit.higherRowSum.eq_1"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSpareCoreBasis1445Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_spare_core_basis1445"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOneBlockProducts.olean" ["RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_1", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_7", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_10", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_11", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_2", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._abel_1", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_3", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_4", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_5", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_6", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_8", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv._proof_9", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv", "RectangularH3.LowDeficit.higher_one_block_kernel_equiv.eq_1", "RectangularH3.LowDeficit.higher_one_block_product_basis._abel_1_2", "RectangularH3.LowDeficit.higher_one_block_product_basis"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSpareCoreAppend1445Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_spare_core_append1445"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualAllSpareCore1522Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_all_spare_core1522"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSpareLabels1522Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_spare_labels1522"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSpareRowSum1522Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_spare_row_sum1522"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0RecordLoadsRelink1300.olean" ["RectangularH3.LowDeficit.higher_t0_load_row._proof_1", "RectangularH3.LowDeficit.higher_t0_load_row._proof_2", "RectangularH3.LowDeficit.higher_t0_load_row", "RectangularH3.LowDeficit.higher_t0_loads_exact_record._simp_1_1", "RectangularH3.LowDeficit.higher_t0_loads_exact_record"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreReserveProductRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.reserveProductImage", "RectangularH3.FiveCorePoles.Cotangent.three_slot_exact_scalar_lift"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0JoinedKernelRelink1300.olean" ["RectangularH3.LowDeficit.higher_t0_same_quotient_kernel_basis._abel_1_1", "RectangularH3.LowDeficit.higher_t0_same_quotient_kernel_basis"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualMarkedSpareScalarJoin1600Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_marked_spare_scalar_join1600"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarAtomWitness1600.olean" ["RectangularH3.LowDeficit.higher_actual_scalar_atom_witness1600.match_1_1", "RectangularH3.LowDeficit.higher_actual_scalar_atom_witness1600.match_1_3", "RectangularH3.LowDeficit.higher_actual_scalar_atom_witness1600"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarFibreHit1624Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_scalar_fibre_hit1624.match_1", "RectangularH3.LowDeficit.higher_actual_scalar_fibre_hit1624.match_3"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreSlotOpenDominanceRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.dominant_slot_map_on_open"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreFirstThreePhysicalRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.physical_onto_smul"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreThreeSlotLeadingRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.first_three_common_leading_scalar"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreGenuineSlotPrescriptionRelink1300.olean" ["RectangularH3.FiveCorePoles.Cotangent.slotPrescription_surjective", "RectangularH3.FiveCorePoles.Cotangent.genuine_three_slot_prescription"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FiveCoreSpareCoreMap.olean" ["RectangularH3.FiveCorePoles.Cotangent.spare_core_map_of_independent_slots"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualHeightSlotsRelink1300.olean" ["RectangularH3.LowDeficit.higherReserveSlotOpen", "RectangularH3.LowDeficit.higherReserveSlotOpen.eq_1", "_private.HigherActualHeightSlotsRelink1300.0.RectangularH3.LowDeficit.higherReserveSlotOpen_eval", "RectangularH3.LowDeficit.higherReserveSlotOpen_independent", "RectangularH3.LowDeficit.higherReserveSlotOpen_linearIndependent", "RectangularH3.LowDeficit.higherReserveSlotOpen_nonzero.match_1_1", "RectangularH3.LowDeficit.higherReserveSlotOpen_nonzero", "RectangularH3.LowDeficit.higher_actual_independent_slot_prescription"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0ObstructionPullbackRelink1300.olean" ["RectangularH3.LowDeficit.higher_t0_obstruction_cells._proof_1", "RectangularH3.LowDeficit.higher_t0_obstruction_cells.match_1", "RectangularH3.LowDeficit.higher_t0_obstruction_cells", "RectangularH3.LowDeficit.higher_t0_obstruction_cell_eval", "RectangularH3.LowDeficit.higher_t0_obstruction_pullback.match_1_1", "RectangularH3.LowDeficit.higher_t0_obstruction_pullback"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0ObstructionHitRelink1300.olean" ["RectangularH3.LowDeficit.higher_t0_obstruction_hit"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarFibreHit1624Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_scalar_fibre_hit1624"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSlotHitJoins1703Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_slot_hit_joins1703.match_1", "RectangularH3.LowDeficit.higher_actual_slot_hit_joins1703.match_3"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSlotLoadEval1552Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_slot_load_eval1552._simp_1_1", "RectangularH3.LowDeficit.higher_actual_slot_load_eval1552"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSlotHitJoins1703Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_slot_hit_joins1703"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCoreFibreNormalized1732Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCoreFibreRawGS1732Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_core_fibre_raw_GS1732.match_1", "RectangularH3.LowDeficit.higher_actual_core_fibre_raw_GS1732.match_3"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualGaugeNormal1703.olean" ["RectangularH3.LowDeficit.higherActualGaugeRecord1703.match_1", "RectangularH3.LowDeficit.higherActualGaugeRecord1703"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedRawCells1703Thin1352.olean" ["RectangularH3.LowDeficit.higherActualJoinedRaw1703._proof_1", "RectangularH3.LowDeficit.higherActualJoinedRaw1703._proof_2", "RectangularH3.LowDeficit.higherActualJoinedRaw1703._proof_3"]
run_cmd x2ReplayHigher001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedTensor1552Thin1352.olean" ["RectangularH3.LowDeficit.higherJoinedTensor1552._proof_1"]
#print axioms RectangularH3.LowDeficit.higher_actual_core_fibre_normalized1732
