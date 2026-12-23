module
public import ModularHigherGroup001140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayHigher011140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedTensor1552Thin1352.olean" ["RectangularH3.LowDeficit.higherJoinedTensor1552._proof_2", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_3", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_4", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_5", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_6", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_7", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_8", "RectangularH3.LowDeficit.higherJoinedTensor1552._proof_9", "RectangularH3.LowDeficit.higherJoinedTensor1552"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedRawCells1703Thin1352.olean" ["RectangularH3.LowDeficit.higherRawRight1703._proof_1", "RectangularH3.LowDeficit.higherRawRight1703", "RectangularH3.LowDeficit.higherActualJoinedRaw1703"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedRawCoordinate1139.olean" ["RectangularH3.LowDeficit.higherRetainedFromRaw.match_1", "RectangularH3.LowDeficit.higherRetainedFromRaw.match_3", "RectangularH3.LowDeficit.higherRetainedFromRaw"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualGaugeNormal1703.olean" ["RectangularH3.LowDeficit.higher_actual_gauge_normal1703._simp_1_1", "RectangularH3.LowDeficit.higher_actual_gauge_normal1703"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualGaugedRawReference1703Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_gauged_raw_reference1703._proof_1_1", "RectangularH3.LowDeficit.higher_actual_gauged_raw_reference1703._proof_1_2", "RectangularH3.LowDeficit.higher_actual_gauged_raw_reference1703.match_1", "RectangularH3.LowDeficit.higher_actual_gauged_raw_reference1703.match_3"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedRawCells1703Thin1352.olean" ["RectangularH3.LowDeficit.higherRawRight1703.eq_1", "RectangularH3.LowDeficit.higher_actual_joined_raw_cells1703._simp_1_1", "RectangularH3.LowDeficit.higher_actual_joined_raw_cells1703.match_1"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedTensor1552Thin1352.olean" ["RectangularH3.LowDeficit.higher_joined_tensor_pure1552"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedRawCells1703Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_joined_raw_eval1703", "RectangularH3.LowDeficit.higher_actual_joined_raw_cells1703"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedRawRoster1703Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_joined_raw_roster1703._proof_1_1", "RectangularH3.LowDeficit.higher_actual_joined_raw_roster1703._proof_1_3", "RectangularH3.LowDeficit.higher_actual_joined_raw_roster1703._simp_1_2", "RectangularH3.LowDeficit.higher_actual_joined_raw_roster1703._simp_1_4"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualMarkedTensorRoster1600Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_marked_tensor_roster1600"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualJoinedRawRoster1703Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_joined_raw_roster1703"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedRawCoordinate1139.olean" ["_private.HigherRetainedRawCoordinate1139.0.RectangularH3.LowDeficit.higher_range_le_of_coordinate_columns1139", "RectangularH3.LowDeficit.higher_retained_coordinate_readback1139"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedNormalRawReadback1139.olean" ["_private.HigherRetainedNormalRawReadback1139.0.RectangularH3.LowDeficit.higher_pi_dual_eval1139", "_private.HigherRetainedNormalRawReadback1139.0.RectangularH3.LowDeficit.higher_rows_dual_annihilator1139", "RectangularH3.LowDeficit.higher_retained_normal_same_raw_reference1139"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualGaugedRawReference1703Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_gauged_raw_reference1703"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRawGSPacket1732Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_normalized_to_GS_packet1732.match_1", "RectangularH3.LowDeficit.higher_actual_normalized_to_GS_packet1732.match_3"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRawGS1703.olean" ["RectangularH3.SharedSpine.Literal.higher_actual_raw_GS1703._proof_1_1", "RectangularH3.SharedSpine.Literal.higher_actual_raw_GS1703._proof_1_2", "RectangularH3.SharedSpine.Literal.higher_actual_raw_GS1703"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRawFrameDimGS1732.olean" ["RectangularH3.SharedSpine.Literal.higher_actual_raw_frame_dim_GS1732._proof_1_1", "RectangularH3.SharedSpine.Literal.higher_actual_raw_frame_dim_GS1732"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRawGSPacket1732Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_normalized_to_GS_packet1732"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCoreFibreRawGS1732Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_core_fibre_raw_GS1732"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherReserveActualSlotsLight1828.olean" ["RectangularH3.LowDeficit.higher_extra_products_fit._proof_1_1", "RectangularH3.LowDeficit.higher_extra_products_fit._proof_1_2", "RectangularH3.LowDeficit.higher_extra_products_fit", "RectangularH3.LowDeficit.higherExtraRowSlot._proof_1", "RectangularH3.LowDeficit.higherExtraRowSlot"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0SlotPlacement1331Light1828.olean" ["RectangularH3.LowDeficit.higherT0ExtraSlot1331._proof_1", "RectangularH3.LowDeficit.higherT0ExtraSlot1331._proof_2", "RectangularH3.LowDeficit.higherT0ExtraSlot1331._proof_3", "RectangularH3.LowDeficit.higherT0ExtraSlot1331", "RectangularH3.LowDeficit.higherT0PhysicalSlot1331._proof_1", "RectangularH3.LowDeficit.higherT0PhysicalSlot1331"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOriginalSlots1759Light1828Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_original_slots1759._proof_1_1", "RectangularH3.LowDeficit.higher_actual_original_slots1759.match_1_2"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0ScalarLabelsLight1828.olean" ["RectangularH3.LowDeficit.higherT0ScalarLabels.match_1", "RectangularH3.LowDeficit.higherT0ScalarLabels.match_3", "RectangularH3.LowDeficit.higherT0ScalarLabels.match_5", "RectangularH3.LowDeficit.higherT0ScalarLabels.match_7", "RectangularH3.LowDeficit.higherT0ScalarLabels._proof_1", "RectangularH3.LowDeficit.higherT0ScalarLabels._proof_2", "RectangularH3.LowDeficit.higherT0ScalarLabels"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualZeroScalarRecordLight1828.olean" ["RectangularH3.LowDeficit.higherZeroAssign._proof_1", "RectangularH3.LowDeficit.higherZeroAssign._proof_2", "RectangularH3.LowDeficit.higherZeroAssign._proof_3", "RectangularH3.LowDeficit.higherZeroAssign"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherZeroScalarBasisLight1828.olean" ["RectangularH3.LowDeficit.higherZeroScalarBasis._proof_1", "RectangularH3.LowDeficit.higherZeroScalarShear._proof_1", "RectangularH3.LowDeficit.higherZeroScalarShear._abel_6", "RectangularH3.LowDeficit.higherZeroScalarShear.match_1", "RectangularH3.LowDeficit.higherZeroScalarShear.match_3", "RectangularH3.LowDeficit.higherZeroScalarShear._proof_2", "RectangularH3.LowDeficit.higherZeroScalarShear._simp_7", "RectangularH3.LowDeficit.higherZeroScalarShear._proof_3", "RectangularH3.LowDeficit.higherZeroScalarShear._proof_4", "RectangularH3.LowDeficit.higherZeroScalarShear._proof_5", "RectangularH3.LowDeficit.higherZeroScalarShear", "RectangularH3.LowDeficit.higherZeroScalarBasis"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCanonicalScalar1552Light1828Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_canonical_scalar1552.match_1"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherZeroScalarBasisLight1828.olean" ["RectangularH3.LowDeficit.higherZeroScalarBasis.eq_1", "RectangularH3.LowDeficit.higher_zero_basis_base._simp_1_3", "RectangularH3.LowDeficit.higher_zero_basis_base._simp_1_4", "RectangularH3.LowDeficit.higher_zero_basis_base"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0SlotRecord1331Light1828.olean" ["RectangularH3.LowDeficit.higher_zero_assign_physical_slot1331", "RectangularH3.LowDeficit.higher_zero_basis_physical_slot1331._simp_1_1", "RectangularH3.LowDeficit.higher_zero_basis_physical_slot1331"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherZeroScalarBasisLight1828.olean" ["RectangularH3.LowDeficit.higher_zero_basis_spare"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualCanonicalScalar1552Light1828Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_canonical_scalar1552"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarSlotIndex1624Light1828Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_scalar_slot_index1624.match_1"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSlotFibres1552Light1828.olean" ["RectangularH3.LowDeficit.higher_actual_slot_fibres1552._proof_1"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherReserveActualSlotsLight1828.olean" ["RectangularH3.LowDeficit.higherWidthSlots._proof_1", "RectangularH3.LowDeficit.higherWidthSlots"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0SlotPlacement1331Light1828.olean" ["RectangularH3.LowDeficit.higher_t0_slot_three_physical_coordinates1331._proof_1", "RectangularH3.LowDeficit.higher_t0_slot_three_physical_coordinates1331"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSlotFibres1552Light1828.olean" ["RectangularH3.LowDeficit.higher_actual_slot_fibres1552"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarSlotIndex1624Light1828Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_scalar_slot_index1624"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOriginalMarks1732Relink1328.olean" ["RectangularH3.LowDeficit.higher_owner_rows_card1732._proof_1_4", "RectangularH3.LowDeficit.higher_owner_rows_card1732"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOriginalSlots1759Light1828Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_original_slots1759"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualScalarOwnerRename1759.olean" ["RectangularH3.LowDeficit.higher_actual_owner_fibre_read1759.match_1", "RectangularH3.LowDeficit.higher_actual_owner_fibre_read1759.match_3", "RectangularH3.LowDeficit.higher_actual_owner_fibre_read1759"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRawRetainedChartGuard1353.olean" ["RectangularH3.LowDeficit.higherHorizontalBlock1353", "RectangularH3.LowDeficit.higherHorizontalPair1353", "RectangularH3.LowDeficit.higherHorizontalTriple1353", "_private.HigherRawRetainedChartGuard1353.0.RectangularH3.LowDeficit.private_inj_chart1353", "RectangularH3.LowDeficit.higher_raw_retained_chart_guard1353"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRawRetainedChartWitness1353.olean" ["RectangularH3.LowDeficit.higher_raw_retained_chart_witness1353.match_1_1", "RectangularH3.LowDeficit.higher_raw_retained_chart_witness1353.match_1_3", "RectangularH3.LowDeficit.higher_raw_retained_chart_witness1353.match_1_5", "RectangularH3.LowDeficit.higher_raw_retained_chart_witness1353"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherRetainedFullOwnerGuard1445.olean" ["RectangularH3.LowDeficit.higher_retained_full_owner_guard1445.match_1_1", "RectangularH3.LowDeficit.higher_retained_full_owner_guard1445.match_1_3", "RectangularH3.LowDeficit.higher_retained_full_owner_guard1445"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualRetainedEval1759Thin1352.olean" ["RectangularH3.LowDeficit.higher_actual_retained_eval1759"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualT0RawOpen1759Light1828Thin1419.olean" ["RectangularH3.LowDeficit.higher_actual_t0_raw_open1759._proof_1_1", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759._proof_1_2", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759._proof_1_3", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759._proof_1_4", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759._proof_1_5", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759._proof_1_6", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759.match_1_7", "RectangularH3.LowDeficit.higher_actual_t0_raw_open1759.match_1_9"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualEdgeAffineTableRelink1300.olean" ["RectangularH3.LowDeficit.higherEdgeAffineTable"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOwnerIteration1312Relink1328.olean" ["RectangularH3.LowDeficit.higherOwnerBank._f", "RectangularH3.LowDeficit.higherOwnerBank", "RectangularH3.LowDeficit.higherOwnerKeep.match_1", "RectangularH3.LowDeficit.higherOwnerKeep._f", "RectangularH3.LowDeficit.higherOwnerKeep", "RectangularH3.LowDeficit.higherOwnerTable._f", "RectangularH3.LowDeficit.higherOwnerTable"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualEdgeLiteralReadbackRelink1300.olean" ["RectangularH3.LowDeficit.higher_actual_edge_literal_readback"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOriginalMarks1732Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_original_marks_read1732"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualEdgeEigenbasis.olean" ["RectangularH3.LowDeficit.higher_edge_actual_eigenbasis"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualPureCoreAppend1159Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_pure_core_append1159"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualTwoEdgeAppend1248Relink1328.olean" ["RectangularH3.LowDeficit.higher_actual_two_edge_append1248"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualOwnerIteration1312Relink1328.olean" ["RectangularH3.LowDeficit.higher_owner_table_keeps1312", "RectangularH3.LowDeficit.higher_actual_owner_iteration1312"]
run_cmd x2ReplayHigher011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/HigherActualSamePPolynomial1624Relink1328.olean" ["RectangularH3.LowDeficit.higherActualSamePPolynomial1624"]
#print axioms RectangularH3.LowDeficit.higher_actual_owner_iteration1312
