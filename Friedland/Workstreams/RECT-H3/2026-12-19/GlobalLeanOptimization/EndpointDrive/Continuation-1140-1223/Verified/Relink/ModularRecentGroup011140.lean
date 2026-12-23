module
public import ModularRecentGroup001140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayRecent011140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedRoster1059.olean" ["RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_10", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_11", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_12", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_13", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_14", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_15", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_16", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_17", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_18", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_19", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_2", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_20", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_21", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_22", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_23", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_24", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_25", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_26", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_27", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_28", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_29", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_3", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_30", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_31", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_32", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_33", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_4", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_5", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_6", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_7", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_8", "RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_9"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedPacket1059.olean" ["RectangularH3.EarlyTransport46.BalancedPacketKey1059"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketPlanCore96.olean" ["RectangularH3.EarlyTransport46.PhysicalPacketPlan96", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.Packet", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.dst", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.sz"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedPacket1059.olean" ["RectangularH3.EarlyTransport46.balancedPacketSize1059.match_1", "RectangularH3.EarlyTransport46.balancedPacketSize1059", "_private.BalancedPacket1059.0.RectangularH3.EarlyTransport46.balanced_packet_total1059._proof_1_1", "_private.BalancedPacket1059.0.RectangularH3.EarlyTransport46.balanced_packet_total1059._proof_1_2", "_private.BalancedPacket1059.0.RectangularH3.EarlyTransport46.balanced_packet_total1059", "RectangularH3.EarlyTransport46.balancedPacketPositions1059", "RectangularH3.EarlyTransport46.balancedPacketStart1059"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedShiftPlan1059.olean" ["RectangularH3.EarlyTransport46.balancedShiftPhysicalPlan1059._proof_1"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedPacket1059.olean" ["RectangularH3.EarlyTransport46.balanced_packet_bound1059._proof_1_1", "RectangularH3.EarlyTransport46.balanced_packet_bound1059._proof_1_2", "RectangularH3.EarlyTransport46.balanced_packet_bound1059._proof_1_6", "RectangularH3.EarlyTransport46.balanced_packet_bound1059", "RectangularH3.EarlyTransport46.balanced_packet_sizes1059._proof_1_1", "RectangularH3.EarlyTransport46.balanced_packet_sizes1059._proof_1_2", "RectangularH3.EarlyTransport46.balanced_packet_sizes1059"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedShiftPlan1059.olean" ["RectangularH3.EarlyTransport46.balancedShiftPhysicalPlan1059._proof_2"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedPacket1059.olean" ["RectangularH3.EarlyTransport46.balanced_packet_position_val1059._proof_1_1", "RectangularH3.EarlyTransport46.balanced_packet_position_val1059"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/ThirdShiftRoute102.olean" ["RectangularH3.EarlyTransport46.thirdShiftQuota102", "_private.ThirdShiftRoute102.0.RectangularH3.EarlyTransport46.shift_class102", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_1", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_2", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_3", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_4", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_5", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_6", "RectangularH3.EarlyTransport46.thirdShiftRoute102._proof_7", "RectangularH3.EarlyTransport46.thirdShiftRoute102"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedShiftPlan1059.olean" ["RectangularH3.EarlyTransport46.balancedShiftPhysicalPlan1059._proof_3", "RectangularH3.EarlyTransport46.balancedShiftPhysicalPlan1059._proof_4", "RectangularH3.EarlyTransport46.balancedShiftPhysicalPlan1059._proof_5", "RectangularH3.EarlyTransport46.balancedShiftPhysicalPlan1059"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedActivePerm1059.olean" ["RectangularH3.EarlyTransport46.grid_of_balanced_permutation1059._proof_1_1"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/CenteredProjectionMatrix78.olean" ["RectangularH3.Centered.AmbientCharge.labelRows"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotLists98.olean" ["RectangularH3.EarlyTransport46.PurePlans98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyWeightedSlots96.olean" ["RectangularH3.EarlyTransport46.cyclicClassUnits96"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotLists98.olean" ["RectangularH3.EarlyTransport46.PureTickets98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.Coords", "RectangularH3.Packet.ListOf"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicPivotPlan97.olean" ["RectangularH3.EarlyTransport46.cyclicPivotFirst97", "RectangularH3.EarlyTransport46.cyclicPivotFull97", "RectangularH3.EarlyTransport46.cyclicPivotLabel97"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyHallCycle52.olean" ["RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_1", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_2", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_3", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_4", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_5", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_6", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_7", "RectangularH3.EarlyTransport46.rotate_twice_ne._proof_1_8", "RectangularH3.EarlyTransport46.rotate_twice_ne"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyOriginalExterior98.olean" ["RectangularH3.EarlyTransport46.cyclic_prev_ne98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyMomentPivots97.olean" ["RectangularH3.EarlyTransport46.momentFactors97"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureCyclicAmbient98.olean" ["RectangularH3.EarlyTransport46.fixedMomentMiddle98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PureCanonicalPacket1059.olean" ["RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan_packet1059._simp_1_1"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyReceiverModulo55.olean" ["RectangularH3.EarlyTransport46.receiverSlot._proof_1", "RectangularH3.EarlyTransport46.receiverSlot"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyWeightedSlots96.olean" ["RectangularH3.EarlyTransport46.cyclicClassSlot96"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyUnusedExterior98.olean" ["RectangularH3.EarlyTransport46.slotWeight98", "RectangularH3.EarlyTransport46.ExteriorFills98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotPart99.olean" ["RectangularH3.EarlyTransport46.Occupied98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketPlanCore96.olean" ["RectangularH3.EarlyTransport46.PhysicalPacketPlan96.route", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.legal"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyOriginalExterior98.olean" ["RectangularH3.EarlyTransport46.receiverBlocked98._proof_1", "RectangularH3.EarlyTransport46.receiverBlocked98", "RectangularH3.EarlyTransport46.ReceiverExterior98", "RectangularH3.EarlyTransport46.actualExteriorEvaluations98._proof_1", "RectangularH3.EarlyTransport46.actualExteriorEvaluations98._proof_2", "RectangularH3.EarlyTransport46.actualExteriorEvaluations98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyClassRoster96.olean" ["RectangularH3.EarlyTransport46.ClassDest96", "RectangularH3.EarlyTransport46.ClassSource96", "RectangularH3.EarlyTransport46.originalClassRoster96._proof_1", "RectangularH3.EarlyTransport46.originalClassRoster96._proof_2", "RectangularH3.EarlyTransport46.originalClassRoster96._proof_3", "RectangularH3.EarlyTransport46.originalClassRoster96._proof_4", "RectangularH3.EarlyTransport46.originalClassRoster96", "RectangularH3.EarlyTransport46.receiverClassRoster96._proof_1", "RectangularH3.EarlyTransport46.receiverClassRoster96._proof_2", "RectangularH3.EarlyTransport46.receiverClassRoster96", "RectangularH3.EarlyTransport46.classAllocation96"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicPivotPlan97.olean" ["RectangularH3.EarlyTransport46.cyclicThirdLabel97", "RectangularH3.EarlyTransport46.CyclicPivotIndex97"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLocalAmbientReceiver98.olean" ["RectangularH3.EarlyTransport46.PureLocalRows98"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicPivotPlan97.olean" ["RectangularH3.EarlyTransport46.cyclicPivotPlan97._proof_1", "RectangularH3.EarlyTransport46.cyclicPivotPlan97._proof_2", "RectangularH3.EarlyTransport46.cyclicPivotPlan97._proof_3"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.Plan"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicPivotPlan97.olean" ["RectangularH3.EarlyTransport46.cyclicPivotPlan97"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.Ambient"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.Plan.eval", "RectangularH3.Packet.Plan.mid"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.box"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.pivot", "RectangularH3.Packet.rowMap._proof_1", "RectangularH3.Packet.rowMap._proof_2", "RectangularH3.Packet.rowMap", "RectangularH3.Packet.pivotMap"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.tang", "RectangularH3.Packet.tangentRows._simp_2", "RectangularH3.Packet.tangentRows._proof_1", "RectangularH3.Packet.tangentRows._proof_2", "RectangularH3.Packet.tangentRows._proof_3", "RectangularH3.Packet.tangentRows"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.front"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/CenteredPlanFront103.olean" ["RectangularH3.Centered.AmbientCharge.pivot_mem_front"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.last_mem"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/CenteredPlanFront103.olean" ["RectangularH3.Centered.AmbientCharge.incoming_arm_mem"]
run_cmd x2ReplayRecent011140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/CenteredProjectionMatrix78.olean" ["RectangularH3.Centered.AmbientCharge.vecMul_labelRows"]
#print axioms RectangularH3.Centered.AmbientCharge.vecMul_labelRows
