module
public import ModularRecentGroup021140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayRecent031140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotLists98.olean" ["RectangularH3.EarlyTransport46.pure_raw_middle_mem_eval98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyWeightedSlots96.olean" ["RectangularH3.EarlyTransport46.cyclicWeightedFibre96._proof_1", "RectangularH3.EarlyTransport46.cyclicWeightedFibre96._proof_2", "RectangularH3.EarlyTransport46.cyclicWeightedFibre96._proof_3", "RectangularH3.EarlyTransport46.cyclicWeightedFibre96._proof_4", "RectangularH3.EarlyTransport46.cyclicWeightedFibre96._proof_5", "RectangularH3.EarlyTransport46.cyclicWeightedFibre96._proof_6", "RectangularH3.EarlyTransport46.cyclicWeightedFibre96"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyReceiverModulo55.olean" ["RectangularH3.EarlyTransport46.ceilSlot_cover._proof_1_1", "RectangularH3.EarlyTransport46.ceilSlot_cover", "RectangularH3.EarlyTransport46.receiverSlotFibre._proof_1", "RectangularH3.EarlyTransport46.receiverSlotFibre._proof_2", "RectangularH3.EarlyTransport46.receiverSlotFibre", "RectangularH3.EarlyTransport46.receiverSlot_card"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyWeightedSlots96.olean" ["RectangularH3.EarlyTransport46.weighted_cyclic_capacity96"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PureSlotsPacket1059.olean" ["RectangularH3.EarlyTransport46.pure_actual_slot_lists_packet1059"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyOriginalExterior98.olean" ["RectangularH3.EarlyTransport46.original_exterior_card98._proof_1_1", "RectangularH3.EarlyTransport46.receiverExteriorFinite98._proof_1", "RectangularH3.EarlyTransport46.receiverExteriorFinite98", "RectangularH3.EarlyTransport46.original_exterior_card98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyUnusedExterior98.olean" ["RectangularH3.EarlyTransport46.exact_exterior_fills98._proof_1_2", "RectangularH3.EarlyTransport46.exact_exterior_fills98._proof_1_3"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyWeightedSlots96.olean" ["RectangularH3.EarlyTransport46.weighted_ticket_total96"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyUnusedExterior98.olean" ["RectangularH3.EarlyTransport46.slotWeight_sum98", "RectangularH3.EarlyTransport46.exact_exterior_fills98", "RectangularH3.EarlyTransport46.original_exterior_fills98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyOriginalExterior98.olean" ["RectangularH3.EarlyTransport46.physical_receiver_completion98._proof_1_1", "RectangularH3.EarlyTransport46.physical_receiver_completion98", "RectangularH3.EarlyTransport46.third_gap_original_completion98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PurePlanPacket1059.olean" ["RectangularH3.EarlyTransport46.grid_of_pure_physical_plan_packet1059"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketCenters98.olean" ["RectangularH3.EarlyTransport46.PacketPhysical98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketPlanCore96.olean" ["RectangularH3.EarlyTransport46.PhysicalPacketPlan96.src", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.origin"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLadderRoster97.olean" ["RectangularH3.EarlyTransport46.routedPacketLabel97", "RectangularH3.EarlyTransport46.donorPacketCat97._proof_1", "RectangularH3.EarlyTransport46.routed_packet_label_injective97", "_private.EarlyLadderRoster97.0.RectangularH3.EarlyTransport46.sigma_fin_value_ext97", "RectangularH3.EarlyTransport46.donorPacketCat97._proof_2", "RectangularH3.EarlyTransport46.donorPacketCat97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketCenters98.olean" ["RectangularH3.EarlyTransport46.packetPhysicalRoster98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLadderRoster97.olean" ["RectangularH3.EarlyTransport46.donor_packet_cat_marks97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketCenters98.olean" ["RectangularH3.EarlyTransport46.physical_packet_roster_marks98", "RectangularH3.EarlyTransport46.packetUnitCenter98._proof_1", "RectangularH3.EarlyTransport46.packetUnitCenter98", "RectangularH3.EarlyTransport46.rawPacketCenter98", "RectangularH3.EarlyTransport46.rawPacketDirection98", "RectangularH3.EarlyTransport46.rawPacketOrder98", "RectangularH3.EarlyTransport46.packetUnitCenter_same98", "RectangularH3.EarlyTransport46.raw_packet_center_exact98._simp_1_2", "RectangularH3.EarlyTransport46.raw_packet_center_exact98._simp_1_3", "RectangularH3.EarlyTransport46.raw_packet_center_exact98", "RectangularH3.EarlyTransport46.raw_packet_direction_exact98", "RectangularH3.EarlyTransport46.raw_packet_order_inside98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyActualPlanLadder97.olean" ["RectangularH3.Packet.planLadderCat97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPlanCenterPremises99.olean" ["RectangularH3.EarlyTransport46.plan_center_geometry99"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCanonicalPureLadder99.olean" ["RectangularH3.EarlyTransport46.rawSourceEmbedding99"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketCenters98.olean" ["RectangularH3.EarlyTransport46.raw_packet_order_injective98._proof_1_1", "RectangularH3.EarlyTransport46.raw_packet_order_injective98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketPlain.olean" ["RectangularH3.Packet.labels"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.output"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPacketLadder97.olean" ["RectangularH3.Packet.packetPick97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSpark.olean" ["RectangularH3.Packet.outPart._proof_1", "RectangularH3.Packet.outPart"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPacketLadder97.olean" ["RectangularH3.Packet.packetPick_earlier97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PaperPivotPartition85.olean" ["RectangularH3.Paper.pivotRest85"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPacketLadder97.olean" ["RectangularH3.Packet.pivotFintype97", "RectangularH3.Packet.packet_pivot_equiv97._proof_1_1"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PaperPivotPartition85.olean" ["RectangularH3.Paper.pivotPartition85", "RectangularH3.Paper.pivotPartition_left85"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPacketLadder97.olean" ["RectangularH3.Packet.packet_pivot_equiv97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.coreVel.eq_1"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketDifference.olean" ["RectangularH3.Packet.divided"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.drift.eq_1"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSeparate.olean" ["RectangularH3.Packet.innerDrift", "RectangularH3.Packet.innerDrift.eq_1"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.actual_inner"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketDifference.olean" ["RectangularH3.Packet.divided.eq_1", "RectangularH3.Packet.normalized", "RectangularH3.Packet.normalized.eq_1", "RectangularH3.Packet.secant", "RectangularH3.Packet.slopeAt.eq_1", "RectangularH3.Packet.norm_identity", "RectangularH3.Packet.secant_left", "RectangularH3.Packet.secant_swap", "RectangularH3.Packet.norm_limit", "RectangularH3.Packet.later_zero"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.actual_later", "RectangularH3.Packet.actual_leader"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.charges"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSeparate.olean" ["RectangularH3.Packet.drift_limit._simp_1_2", "RectangularH3.Packet.drift_limit", "RectangularH3.Packet.innerMap"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketLimit.olean" ["RectangularH3.Packet.cancellation_mem"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.overflow"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSeparate.olean" ["RectangularH3.Packet.charge_separated"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.extract_crossed"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCharges.olean" ["RectangularH3.Packet.ownerSpan", "RectangularH3.Packet.owner_rows"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketPlain.olean" ["RectangularH3.Packet.rows_sum", "RectangularH3.Packet.from_kernel"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSpark.olean" ["RectangularH3.Packet.inPart._proof_1", "RectangularH3.Packet.inPart", "RectangularH3.Packet.split_vec", "RectangularH3.Packet.kernel_assignment"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketPlain.olean" ["RectangularH3.Packet.plain_core"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPacketLadder97.olean" ["RectangularH3.Packet.packet_plain_all97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyActualPlanLadder97.olean" ["RectangularH3.Packet.actual_plan_ladder97"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyMomentPlanLadder98.olean" ["RectangularH3.Packet.moment_plan_ladder98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCanonicalPureLadder99.olean" ["RectangularH3.EarlyTransport46.canonical_moment_pure_ladder99"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotLadderMatch98.olean" ["RectangularH3.EarlyTransport46.physical_ticket_matches_ladder98._proof_1_3", "RectangularH3.EarlyTransport46.physical_ticket_matches_ladder98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPositiveTicketOrigin99.olean" ["RectangularH3.EarlyTransport46.positive_ticket_origin99._proof_1_1", "RectangularH3.EarlyTransport46.positive_ticket_origin99._proof_1_2", "RectangularH3.EarlyTransport46.positive_ticket_origin99._proof_1_3", "RectangularH3.EarlyTransport46.positive_ticket_origin99"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPurePhysicalSupport98.olean" ["RectangularH3.EarlyTransport46.packet_middle_ordinary98"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyTicketLadderOrigin100.olean" ["RectangularH3.EarlyTransport46.raw_ticket_ordinary100"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PureCanonicalPacket1059.olean" ["RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan_packet1059"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPurePlanNumericBook102.olean" ["RectangularH3.EarlyTransport46.roster_of_count102._proof_1", "RectangularH3.EarlyTransport46.roster_of_count102"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/ThirdShiftCapacity102.olean" ["RectangularH3.EarlyTransport46.third_shift_weighted_delivery102", "RectangularH3.EarlyTransport46.third_shift_weighted_slot102._proof_1_1", "RectangularH3.EarlyTransport46.third_shift_weighted_slot102"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedActivePerm1059.olean" ["RectangularH3.EarlyTransport46.grid_of_balanced_permutation1059"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedRoster1059.olean" ["RectangularH3.Backwards107.variable_balanced_grid_of_roster1059"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedOne1059.olean" ["RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_1"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EvenT5GenericShape0933.olean" ["RectangularH3.EarlyTransport46.EvenT5.U"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedOne1059.olean" ["RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_10", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_11", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_12", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_13", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_4"]
run_cmd x2ReplayRecent031140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EvenT5GenericShape0933.olean" ["RectangularH3.EarlyTransport46.EvenT5.perm._proof_1", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_12", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_2", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_3", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_13", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_14", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_4", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_5", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_6", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_7", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_15", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_10", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_11"]
#print axioms RectangularH3.Backwards107.variable_balanced_grid_of_roster1059
