module
public import ModularRecentGroup011140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayRecent021140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketQuotient.olean" ["RectangularH3.Packet.QuotientSplit", "RectangularH3.Packet.QuotientSplit.killed", "RectangularH3.Packet.QuotientSplit.split", "RectangularH3.Packet.QuotientSplit.exact"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/CenteredIncoming105.olean" ["RectangularH3.Centered.AmbientCharge.incoming_arm_of_onto"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketReceiver.olean" ["RectangularH3.Packet.axis"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicHeads98.olean" ["RectangularH3.EarlyTransport46.axis_eq_single98", "RectangularH3.EarlyTransport46.cyclic_front_heads98._aux_1", "RectangularH3.EarlyTransport46.cyclic_front_heads98._aux_1_1", "RectangularH3.EarlyTransport46.cyclic_front_heads98._proof_1_3", "RectangularH3.EarlyTransport46.cyclic_front_heads98._proof_3"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.first_mem", "RectangularH3.Packet.middle_mem"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicHeads98.olean" ["RectangularH3.EarlyTransport46.cyclic_front_heads98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyCyclicPivotPlan97.olean" ["RectangularH3.EarlyTransport46.cyclic_third_labels_inj97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyFixedMiddleGlue98.olean" ["RectangularH3.EarlyTransport46.ThirdRaw98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRecipe.olean" ["RectangularH3.Packet.RowKey", "RectangularH3.Packet.valAt"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyFixedMiddleGlue98.olean" ["RectangularH3.EarlyTransport46.fixedMiddleBlockPoly98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketAssembly.olean" ["RectangularH3.Packet.block"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyFixedMiddleGlue98.olean" ["RectangularH3.EarlyTransport46.fixed_middle_eval98", "RectangularH3.EarlyTransport46.thirdRaw98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCharts.olean" ["RectangularH3.Packet.Chart", "RectangularH3.Packet.Chart.all", "RectangularH3.Packet.Chart.ex", "RectangularH3.Packet.Chart.mono"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketReceiver.olean" ["RectangularH3.Packet.all_boxes"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCharts.olean" ["RectangularH3.Packet.chart_surjective"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketDifference.olean" ["RectangularH3.Packet.slopeAt"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.coreSlope", "RectangularH3.Packet.coreVel"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketLimit.olean" ["RectangularH3.Packet.limitRows._proof_1", "RectangularH3.Packet.limitRows._proof_2", "RectangularH3.Packet.limitRows._proof_3", "RectangularH3.Packet.limitRows"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSeparate.olean" ["RectangularH3.Packet.centered"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.family"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.radial"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.transfer"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSeparate.olean" ["RectangularH3.Packet.separated"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.coreSpace"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTarget.olean" ["RectangularH3.Packet.complex_of_top"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketLimit.olean" ["RectangularH3.Packet.eventually_top", "RectangularH3.Packet.punctured_ne_zero", "RectangularH3.Packet.exists_top"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.grid_of_core"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyFixedMiddleGlue98.olean" ["RectangularH3.EarlyTransport46.grid_of_fixed_middle_literal_rows98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureCyclicAmbient98.olean" ["RectangularH3.EarlyTransport46.grid_of_pure_cyclic_ambient98._aux_1_1", "RectangularH3.EarlyTransport46.grid_of_pure_cyclic_ambient98._proof_1_3"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/CenteredProjectionMatrix78.olean" ["RectangularH3.Centered.AmbientCharge.labelRows.eq_1"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyMomentPivots97.olean" ["RectangularH3.EarlyTransport46.moment_rows_right_onto97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketQuotient.olean" ["RectangularH3.Packet.QuotientSplit.lifted"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyFullPivotWitness97.olean" ["RectangularH3.EarlyTransport46.moment_full_pivot_onto97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyComplementPivots97.olean" ["RectangularH3.EarlyTransport46.moment_complement_minor97._proof_1_1", "RectangularH3.EarlyTransport46.moment_complement_minor97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSpark.olean" ["RectangularH3.Packet.Spark"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyComplementPivots97.olean" ["RectangularH3.EarlyTransport46.moment_projected_spark97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyMomentPivots97.olean" ["RectangularH3.EarlyTransport46.moment_rows_onto97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketQuotient.olean" ["RectangularH3.Packet.quotient_split._proof_1_1", "RectangularH3.Packet.quotient_split"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyMomentPivots97.olean" ["RectangularH3.EarlyTransport46.moment_quotient_split97"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLocalAmbientReceiver98.olean" ["RectangularH3.EarlyTransport46.pureReceiverKeys98.match_1", "RectangularH3.EarlyTransport46.pureReceiverKeys98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlySlotThirdWitness102.olean" ["RectangularH3.EarlyTransport46.frozen_actual_third_axes102"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLocalAmbientReceiver98.olean" ["RectangularH3.EarlyTransport46.liftReceiverAxis98._proof_1", "RectangularH3.EarlyTransport46.liftReceiverAxis98._proof_2", "RectangularH3.EarlyTransport46.liftReceiverAxis98", "RectangularH3.EarlyTransport46.liftReceiverAxis98.eq_1"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketStarQuot.olean" ["RectangularH3.Packet.Star.sum_axis"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCharges.olean" ["RectangularH3.Packet.middleBox._proof_1", "RectangularH3.Packet.middleBox._proof_2", "RectangularH3.Packet.middleBox"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketReceiver.olean" ["RectangularH3.Packet.expand_rows", "RectangularH3.Packet.thirdBox._proof_1", "RectangularH3.Packet.thirdBox._proof_2", "RectangularH3.Packet.thirdBox", "RectangularH3.Packet.slot_rows"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLocalAmbientReceiver98.olean" ["RectangularH3.EarlyTransport46.pure_receiver_ambient_rank98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyLocalAmbientSeed98.olean" ["RectangularH3.EarlyTransport46.pure_receiver_ambient_seed98._simp_1_3", "RectangularH3.EarlyTransport46.pure_receiver_ambient_seed98.match_1_1", "RectangularH3.EarlyTransport46.pure_receiver_ambient_seed98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.Plan.dest", "RectangularH3.Packet.Plan.owner"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketLimit.olean" ["RectangularH3.Packet.punctured_tendsto", "RectangularH3.Packet.leading_mem"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.base_le_radial"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketLimit.olean" ["RectangularH3.Packet.constant_mem"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.drift", "RectangularH3.Packet.driftMap", "RectangularH3.Packet.Plan.slope"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketRows.olean" ["RectangularH3.Packet.box_add", "RectangularH3.Packet.box_smul", "RectangularH3.Packet.box_sub", "RectangularH3.Packet.crossed_in_actual", "RectangularH3.Packet.crossed_in_radial"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketTransfer.olean" ["RectangularH3.Packet.normalized_radial._abel_1_4", "RectangularH3.Packet.normalized_radial", "RectangularH3.Packet.mixed_sum", "RectangularH3.Packet.pivots_le", "RectangularH3.Packet.front_le"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketSeparate.olean" ["RectangularH3.Packet.center_difference", "RectangularH3.Packet.change_limit", "RectangularH3.Packet.valid_centers", "RectangularH3.Packet.front_separated"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketDifference.olean" ["RectangularH3.Packet.vanish_pow", "RectangularH3.Packet.power_separated", "RectangularH3.Packet.slope_separated"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketCore.olean" ["RectangularH3.Packet.usable_slopes", "RectangularH3.Packet.front_core"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureCyclicAmbient98.olean" ["RectangularH3.EarlyTransport46.grid_of_pure_cyclic_ambient98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotPart99.olean" ["RectangularH3.EarlyTransport46.occupiedLoad99", "RectangularH3.EarlyTransport46.occupiedTicket99"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotLists98.olean" ["RectangularH3.EarlyTransport46.rawSlotEvaluation98", "RectangularH3.EarlyTransport46.pure_raw_eval_consistent98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPhysicalPacketPlanCore96.olean" ["RectangularH3.EarlyTransport46.PhysicalPacketPlan96.addr", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.start", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.address", "RectangularH3.EarlyTransport46.PhysicalPacketPlan96.sizes"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPurePhysicalSupport98.olean" ["RectangularH3.EarlyTransport46.pureMiddleOffset98._proof_1", "RectangularH3.EarlyTransport46.pureMiddleOffset98._proof_2", "RectangularH3.EarlyTransport46.pureMiddleOffset98._proof_3", "RectangularH3.EarlyTransport46.pureMiddleOffset98._proof_4", "RectangularH3.EarlyTransport46.pureMiddleOffset98", "RectangularH3.EarlyTransport46.packetMiddleAddress98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyReceiverModulo55.olean" ["RectangularH3.EarlyTransport46.packetModulo_injective._proof_1_1", "RectangularH3.EarlyTransport46.packetModulo_injective._proof_1_2", "RectangularH3.EarlyTransport46.packetModulo_injective._proof_1_3", "RectangularH3.EarlyTransport46.packetModulo_injective._proof_1_4", "RectangularH3.EarlyTransport46.packetModulo_injective._proof_1_5", "RectangularH3.EarlyTransport46.packetModulo_injective._proof_1_6", "RectangularH3.EarlyTransport46.packetModulo_injective"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPurePhysicalSupport98.olean" ["RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_1", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_2", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_3", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_4", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_5", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_6", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_7", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98._proof_1_8", "RectangularH3.EarlyTransport46.pureMiddleOffset_injective98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PacketMiddle1059.olean" ["_private.PacketMiddle1059.0.RectangularH3.EarlyTransport46.sigmaFinValueExt1059", "RectangularH3.EarlyTransport46.occupied_middle_distinct1059"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPureSlotLists98.olean" ["RectangularH3.EarlyTransport46.rawSlotMiddle98"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/PureRawMiddlePacket1059.olean" ["RectangularH3.EarlyTransport46.pure_raw_middle_injective_packet1059"]
run_cmd x2ReplayRecent021140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyPurePhysicalSupport98.olean" ["RectangularH3.EarlyTransport46.packet_middle_receiver98"]
#print axioms RectangularH3.EarlyTransport46.packet_middle_receiver98
