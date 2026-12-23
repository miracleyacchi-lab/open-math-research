module
public import ModularMixedGroup001059
import all ModularMixedGroup001059
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayMixed011059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeCoordinateWitness1352.olean" ["RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_19", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_2", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_20", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_21", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_3", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_4", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_5", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_6", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_7", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_8", "RectangularH3.X2.cotype_three_coordinate_witness1352._proof_1_9", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.coordinate_frame_avoids1352", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_1", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_2", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_6", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_3", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_4", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_5", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352._proof_7", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand1352", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand_avoid1352._proof_1_1", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand_avoid1352._proof_1_2", "_private.X2CotypeCoordinateWitness1352.0.RectangularH3.X2.skipBand_avoid1352", "RectangularH3.X2.cotype_three_coordinate_witness1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeRawOpen1352.olean" ["RectangularH3.X2.cotype_triple_eval1352", "RectangularH3.X2.cotype_triple_point1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeLiteralTests1352.olean" ["_private.X2CotypeLiteralTests1352.0.RectangularH3.X2.cotype_triple_inl1352", "_private.X2CotypeLiteralTests1352.0.RectangularH3.X2.cotype_triple_inr1352", "RectangularH3.X2.cotype_triple_test1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeCommonPhysical1352.olean" ["RectangularH3.X2.x2_cotype_common_physical1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFullPolynomialRead1444.olean" ["RectangularH3.X2.x2_cotype_basic_cleared_eval1444", "RectangularH3.X2.x2_cotype_full_polynomial_frame_read1444"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeMixedNativeOrigin2253.olean" ["_private.X2CotypeMixedNativeOrigin2253.0.RectangularH3.X2.cotype_mixed_ambient_slot_read2253", "RectangularH3.X2.x2_cotype_mixed_native_origin_read2253"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerAssignment1444.olean" ["RectangularH3.X2.cotypeOwnerSource1444", "RectangularH3.X2.cotypeOwnerFrame1444"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedStarlessOwner2253.olean" ["RectangularH3.X2.cotypeStarlessOwnerSource2253", "RectangularH3.X2.cotypeStarlessOwnerFrame2253"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalKernelPivot0203.olean" ["RectangularH3.X2.physical_kernel_numerator_eval0203"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeIntersectionNumerator1352.olean" ["_private.X2CotypeIntersectionNumerator1352.0.RectangularH3.X2.cotype_fromCols_map1352", "RectangularH3.X2.cotype_universal_intersection_eval1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalKernelPivot0203.olean" ["RectangularH3.X2.physical_kernel_columns_vanish0203"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeIntersectionNumerator1352.olean" ["_private.X2CotypeIntersectionNumerator1352.0.RectangularH3.X2.cotype_intersection_of_kernel1352", "RectangularH3.X2.cotype_intersection_numerator_le1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalKernelPivot0203.olean" ["RectangularH3.X2.actual_pivot_insertion_readback0203", "RectangularH3.X2.physical_kernel_numerator_range0203"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeIntersectionNumerator1352.olean" ["RectangularH3.X2.cotype_intersection_numerator_exact1352", "RectangularH3.X2.cotype_universal_intersection_exact1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NearPivot0922.olean" ["RectangularH3.X2.near_minor_pivot_of_kernel0922"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypePhysicalTargetPoint1419.olean" ["_private.X2CotypePhysicalTargetPoint1419.0.RectangularH3.X2.cotype_pick_full_rows1352._proof_1_1", "_private.X2CotypePhysicalTargetPoint1419.0.RectangularH3.X2.cotype_pick_full_rows1352", "RectangularH3.X2.cotype_physical_target_point1419"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerAssignment1444.olean" ["RectangularH3.X2.CotypeOwnerSlot1444.casesOn", "RectangularH3.X2.CotypeOwnerSlot1444.ctorIdx"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerRawAdmission1444.olean" ["RectangularH3.X2.x2SetCotypeOwnerTarget1444._sparseCasesOn_1", "RectangularH3.X2.x2SetCotypeOwnerTarget1444.match_1", "RectangularH3.X2.x2SetCotypeOwnerTarget1444"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CommonOutgoing77_0330.olean" ["RectangularH3.X2.extend_prescribed_intersections_0245._proof_1_1", "_private.X2CommonOutgoing77_0330.0.RectangularH3.X2.retain_inf_add_line_0245", "RectangularH3.X2.extend_prescribed_intersections_0245"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeLiteralSourceSlots1741.olean" ["RectangularH3.X2.x2CotypeLiteralSourceSlots1741._sparseCasesOn_1", "RectangularH3.X2.x2CotypeLiteralSourceSlots1741.match_1", "RectangularH3.X2.x2CotypeLiteralSourceSlots1741"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNoneReceiverSource0225.olean" ["RectangularH3.X2.x2_actual_none_receiver_source0225._proof_1_2"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedSourceCompletion1616.olean" ["RectangularH3.X2.x2_cotype_fixed_source_completion1616._proof_1_1", "RectangularH3.X2.x2_cotype_fixed_source_completion1616._proof_1_2"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeSourceBasis1419.olean" ["RectangularH3.X2.x2_cotype_source_basis1419.match_1_1", "RectangularH3.X2.x2_cotype_source_basis1419.match_1_3", "_private.X2CotypeSourceBasis1419.0.RectangularH3.X2.sum_extend_preserves1419", "RectangularH3.X2.x2_cotype_source_basis1419"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedSourceCompletion1616.olean" ["_private.X2CotypeFixedSourceCompletion1616.0.RectangularH3.X2.cotype_matrix_of_basis_det1616", "RectangularH3.X2.x2_cotype_fixed_source_completion1616"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeStarlessSource2253.olean" ["RectangularH3.X2.x2_cotype_starless_source2253"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNoneReceiverSource0225.olean" ["RectangularH3.X2.x2_actual_none_receiver_source0225"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeAdaptedTarget1949.olean" ["RectangularH3.X2.x2_cotype_adapted_target1949._proof_1_3", "RectangularH3.X2.x2_cotype_adapted_target1949.match_1_1", "RectangularH3.X2.x2_cotype_adapted_target1949"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeTargetIntersection1949.olean" ["RectangularH3.X2.x2_cotype_target_intersection1949._proof_1_1", "RectangularH3.X2.x2_cotype_target_intersection1949._proof_1_2", "RectangularH3.X2.x2_cotype_target_intersection1949"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualNoneReceiverTarget0225.olean" ["RectangularH3.X2.x2_actual_none_receiver_target0225"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerFrameRange1858.olean" ["RectangularH3.X2.x2_cotype_owner_frame_range1858"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerRankTarget1949.olean" ["RectangularH3.X2.x2_cotype_owner_rank_target1949"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FixedReceiverTarget2113.olean" ["RectangularH3.X2.x2_fixed_receiver_target2113"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedActualLocalSeed0338.olean" ["RectangularH3.X2.x2_mixed_actual_local_seed0338._proof_1_1"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperAmbientReceiver0225.olean" ["RectangularH3.X2.x2_ambient_literal_read0225"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryBankWitness0338.olean" ["RectangularH3.X2.x2_ordinary_bank_witness0338._proof_1_1"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperOriginalLabels2159.olean" ["RectangularH3.X2.x2_paper_floor_cotype2159._proof_1_1", "RectangularH3.X2.x2_paper_floor_cotype2159._proof_1_2", "RectangularH3.X2.x2_paper_floor_cotype2159._proof_1_3", "RectangularH3.X2.x2_paper_floor_cotype2159"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FreshReceiverOut2113.olean" ["RectangularH3.X2.x2_fresh_receiver_out2113._proof_1_1", "RectangularH3.X2.x2_fresh_receiver_out2113._proof_1_2", "RectangularH3.X2.x2_fresh_receiver_out2113"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperSameReceiverBanks2159.olean" ["RectangularH3.X2.x2_paper_same_receiver_banks2159._proof_1_1", "RectangularH3.X2.x2_paper_same_receiver_banks2159._proof_1_2", "RectangularH3.X2.x2_paper_same_receiver_banks2159._proof_1_3", "RectangularH3.X2.x2_paper_same_receiver_banks2159"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2OrdinaryBankWitness0338.olean" ["RectangularH3.X2.x2_ordinary_bank_witness0338"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedDiagonal1352.olean" ["RectangularH3.X2.markedPhysicalDiagonal1352", "RectangularH3.X2.marked_physical_diagonal_read1352"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeLiteralSourceSlots1741.olean" ["RectangularH3.X2.x2_cotype_literal_source_slots1741"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeBasicSlopeClear1419.olean" ["RectangularH3.X2.x2_cotype_basic_cleared_exact1419"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedMarkedSource1616.olean" ["RectangularH3.X2.x2_cotype_fixed_marked_source1616"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeMarkedSourceBlocks1741.olean" ["RectangularH3.X2.x2_cotype_marked_source_blocks1741"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedSourceSlots1702.olean" ["RectangularH3.X2.x2_cotype_fixed_source_slots1702"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalSourceOnly2033.olean" ["RectangularH3.X2.x2_physical_source_only2033._proof_1_1", "RectangularH3.X2.x2_physical_source_only2033"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PointedSourceExplicit0338.olean" ["RectangularH3.X2.x2_pointed_source_explicit0338"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedActualLocalSeed0338.olean" ["RectangularH3.X2.x2_mixed_actual_local_seed0338"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MixedNativeYOpen0338.olean" ["RectangularH3.X2.x2_mixed_native_y_open0338"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualFullOwnerRankGeneric0615.olean" ["RectangularH3.X2.x2_actual_full_owner_rank_generic0615"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedPhysicalRecord0450.olean" ["RectangularH3.X2.MarkedShortPhysical0450.Jj", "RectangularH3.X2.MarkedShortPhysical0450.hBasic", "RectangularH3.X2.MarkedShortPhysical0450.hYj", "RectangularH3.X2.MarkedShortPhysical0450.Di", "RectangularH3.X2.MarkedShortPhysical0450.Jp", "RectangularH3.X2.MarkedShortPhysical0450.N", "RectangularH3.X2.MarkedShortPhysical0450.Next", "RectangularH3.X2.MarkedShortPhysical0450.Out", "RectangularH3.X2.MarkedShortPhysical0450.v", "RectangularH3.X2.MarkedShortPhysical0450.w", "RectangularH3.X2.MarkedShortPhysical0450.z'", "RectangularH3.X2.MarkedShortPhysical0450.hH0", "RectangularH3.X2.MarkedShortPhysical0450.hJNext", "RectangularH3.X2.MarkedShortPhysical0450.hJOut", "RectangularH3.X2.MarkedShortPhysical0450.hJS", "RectangularH3.X2.MarkedShortPhysical0450.hJW", "RectangularH3.X2.MarkedShortPhysical0450.hJjUg", "RectangularH3.X2.MarkedShortPhysical0450.hJjUi", "RectangularH3.X2.MarkedShortPhysical0450.hJpRange", "RectangularH3.X2.MarkedShortPhysical0450.hN", "RectangularH3.X2.MarkedShortPhysical0450.hNW", "RectangularH3.X2.MarkedShortPhysical0450.hNextKer", "RectangularH3.X2.MarkedShortPhysical0450.hOutDim", "RectangularH3.X2.MarkedShortPhysical0450.hOutKer", "RectangularH3.X2.MarkedShortPhysical0450.hOutUg", "RectangularH3.X2.MarkedShortPhysical0450.hOutUi", "RectangularH3.X2.MarkedShortPhysical0450.hSN", "RectangularH3.X2.MarkedShortPhysical0450.hSi", "RectangularH3.X2.MarkedShortPhysical0450.hUiNext", "RectangularH3.X2.MarkedShortPhysical0450.hV", "RectangularH3.X2.MarkedShortPhysical0450.hVi", "RectangularH3.X2.MarkedShortPhysical0450.hWi", "RectangularH3.X2.MarkedShortPhysical0450.hYi"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2StarlessWave2253.olean" ["RectangularH3.X2.x2_starless_wave_diag2253"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedWaveSpan0338.olean" ["RectangularH3.X2.marked_wave_span_eq0338"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedJSlots0411.olean" ["RectangularH3.X2.x2_actual_marked_j_slots0411._proof_1_1"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedMarkCoordinates1741.olean" ["RectangularH3.X2.x2_cotype_fixed_mark_coordinates1741"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualTargetCoefficient1419.olean" ["RectangularH3.X2.x2_actual_target_coefficient1419", "RectangularH3.X2.x2_actual_bank_coefficient1419"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOwnerRawAdmission1444.olean" ["RectangularH3.X2.x2_cotype_owner_raw_admission1444"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeFixedPhysicalOwner1616.olean" ["RectangularH3.X2.x2_cotype_fixed_physical_owner1616"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActivePhysicalOwnerSlots2113.olean" ["RectangularH3.X2.x2_active_physical_owner_slots2113"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2AnchoredMarkedISlots0143.olean" ["RectangularH3.X2.x2_anchored_marked_i_slots0143"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedJSlots0411.olean" ["RectangularH3.X2.x2_actual_marked_j_slots0411"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualMarkedShortSameRaw0450.olean" ["RectangularH3.X2.x2_actual_marked_short_same_raw0450._proof_1_1"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedPhysicalRecord0450.olean" ["RectangularH3.X2.MarkedShortPhysical0450.hJjI", "RectangularH3.X2.MarkedShortPhysical0450.hNextDim"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PaperAmbientReceiver0225.olean" ["RectangularH3.X2.x2_paper_ambient_receiver0225"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2MarkedNativeTable0450.olean" ["RectangularH3.X2.x2_marked_native_table0450"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2NormalizedQuotient0203.olean" ["RectangularH3.X2.normalized_quot_ker0203", "RectangularH3.X2.actual_normalized_quot_ker0203"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2PhysicalProjectionAlign2033.olean" ["RectangularH3.X2.x2_physical_projection_align2033"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2SameReceiverTop2159.olean" ["RectangularH3.X2.x2_same_receiver_top_and_quot2159"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ShortH0ThreeSlotsSameRaw0450.olean" ["RectangularH3.X2.x2_short_H0_from_three_slots_same_raw0450._sparseCasesOn_1_1", "RectangularH3.X2.x2_short_H0_from_three_slots_same_raw0450.match_1_1"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FullFreeColumnRank0134.olean" ["RectangularH3.X1.freeThirdColumn0134._proof_1", "RectangularH3.X1.freeThirdColumn0134._proof_2", "RectangularH3.X1.freeThirdColumn0134", "RectangularH3.X1.augmentedFreeThird0134"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RadoFiniteTransport0113.olean" ["RectangularH3.X1.finite_sup_map_mkQ0113"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2RadoSteps0113.olean" ["RectangularH3.X1.quotient_rank_add_base0113._proof_1_1", "RectangularH3.X1.quotient_rank_add_base0113"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2FullFreeColumnRank0134.olean" ["RectangularH3.X1.span_freeThird_coordinate_columns0134", "RectangularH3.X1.augmented_freeThird_rank_readback0134"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2ActualFullFreeOrbit0134.olean" ["RectangularH3.X2.X2RawReceiver0134.freeBasicY"]
run_cmd x2ReplayMixed011059 "/workspace/scratch/2ad3bf610b58/h3-xinput-1015/ArithmeticExactSelection/SelectedHard/X2CotypeOriginalThirdSeed1702.olean" ["RectangularH3.X2.cotypeOriginalThirdSeed1702", "RectangularH3.X2.cotypeOriginalThirdSeed1702.eq_1", "RectangularH3.X2.cotype_original_third_seed1702._simp_1_2"]
#print axioms RectangularH3.X2.cotype_original_third_seed1702._simp_1_2
