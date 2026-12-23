module
public import ModularP49RemainingValids1140
import all ModularRecentGroup011140
public import Mathlib.Tactic.NormNum.Prime
public meta import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayLight8001140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyActivePerm0338.olean" ["RectangularH3.EarlyTransport46.grid_of_active_permutation0338._proof_1_1"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/PureCanonicalActive2253.olean" ["RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan_active2253._simp_1_1"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyPurePhysicalSupport98.olean" ["RectangularH3.EarlyTransport46.occupied_middle_distinct98._proof_1_1", "RectangularH3.EarlyTransport46.occupied_middle_distinct98._proof_1_2", "_private.EarlyPurePhysicalSupport98.0.RectangularH3.EarlyTransport46.sigmaFinValueExt98", "RectangularH3.EarlyTransport46.occupied_middle_distinct98"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/PureRawMiddleActive2253.olean" ["RectangularH3.EarlyTransport46.pure_raw_middle_injective_active2253"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/PureSlotsActive2253.olean" ["RectangularH3.EarlyTransport46.pure_actual_slot_lists_active2253"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/PurePlanActive2253.olean" ["RectangularH3.EarlyTransport46.grid_of_pure_physical_plan_active2253"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/PureCanonicalActive2253.olean" ["RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan_active2253"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdConsecutivePackets102.olean" ["RectangularH3.EarlyTransport46.ThirdPacketKey102", "RectangularH3.EarlyTransport46.thirdPacketSize102.match_1", "RectangularH3.EarlyTransport46.thirdPacketSize102", "_private.ThirdConsecutivePackets102.0.RectangularH3.EarlyTransport46.third_packet_total102._proof_1_1", "_private.ThirdConsecutivePackets102.0.RectangularH3.EarlyTransport46.third_packet_total102._proof_1_2", "_private.ThirdConsecutivePackets102.0.RectangularH3.EarlyTransport46.third_packet_total102", "RectangularH3.EarlyTransport46.thirdPacketPositions102", "RectangularH3.EarlyTransport46.thirdPacketStart102"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdShiftPhysicalPlan102.olean" ["RectangularH3.EarlyTransport46.thirdShiftPhysicalPlan102._proof_1"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdConsecutivePackets102.olean" ["RectangularH3.EarlyTransport46.third_packet_sizes102._proof_1_4", "RectangularH3.EarlyTransport46.third_packet_sizes102._proof_1_5", "RectangularH3.EarlyTransport46.third_packet_sizes102"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdShiftPhysicalPlan102.olean" ["RectangularH3.EarlyTransport46.thirdShiftPhysicalPlan102._proof_2"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdConsecutivePackets102.olean" ["RectangularH3.EarlyTransport46.third_packet_position_val102"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdShiftPhysicalPlan102.olean" ["RectangularH3.EarlyTransport46.thirdShiftPhysicalPlan102._proof_3", "RectangularH3.EarlyTransport46.thirdShiftPhysicalPlan102._proof_4", "RectangularH3.EarlyTransport46.thirdShiftPhysicalPlan102._proof_5", "RectangularH3.EarlyTransport46.thirdShiftPhysicalPlan102"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyActivePerm0338.olean" ["RectangularH3.EarlyTransport46.grid_of_active_permutation0338"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyActiveGate0338.olean" ["RectangularH3.Backwards107.grid_of_active_gate0338", "RectangularH3.Backwards107.valid_active_permutation0338._proof_1_1", "RectangularH3.Backwards107.valid_active_permutation0338"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyGroupedGate0411.olean" ["RectangularH3.Backwards107.grouped_quota_exact0411"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.Packet", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.sz", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.addr", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.dst", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.route", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.src", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.start", "RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.sizes"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketGroupedAddresses.olean" ["RectangularH3.EarlyTransport46.finFromGroupedCounts._proof_1", "RectangularH3.EarlyTransport46.finFromGroupedCounts", "RectangularH3.EarlyTransport46.swapGroupedAddresses._proof_1", "RectangularH3.EarlyTransport46.swapGroupedAddresses._proof_2", "RectangularH3.EarlyTransport46.swapGroupedAddresses", "RectangularH3.EarlyTransport46.groupedPacketRoute"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketSplitNext.olean" ["RectangularH3.EarlyTransport46.splitThirdPacketNext"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next._proof_1", "RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next._proof_2"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketSplitNext.olean" ["RectangularH3.EarlyTransport46.splitThirdPacketNext_mem._proof_1_3", "RectangularH3.EarlyTransport46.splitThirdPacketNext_mem._proof_1_4", "RectangularH3.EarlyTransport46.splitThirdPacketNext_mem._simp_1_2", "RectangularH3.EarlyTransport46.splitThirdPacketNext_mem"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketContiguousNext.olean" ["RectangularH3.EarlyTransport46.thirdPacketSizeNext._proof_1", "RectangularH3.EarlyTransport46.thirdPacketSizeNext._proof_2", "RectangularH3.EarlyTransport46.thirdPacketSizeNext"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next._proof_3"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketSplitNext.olean" ["RectangularH3.EarlyTransport46.splitThirdPacketNext_sum._proof_1_2", "RectangularH3.EarlyTransport46.splitThirdPacketNext_sum._proof_1_3", "RectangularH3.EarlyTransport46.splitThirdPacketNext_sum"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketContiguousNext.olean" ["_private.ThirdPacketContiguousNext.0.RectangularH3.EarlyTransport46.sum_ofFn_third_next", "RectangularH3.EarlyTransport46.thirdPacketSizeNext_sum", "RectangularH3.EarlyTransport46.thirdPacketInnerNext", "RectangularH3.EarlyTransport46.thirdPacketInnerNext_value", "RectangularH3.EarlyTransport46.thirdPacketOuterNext", "RectangularH3.EarlyTransport46.thirdPacketOuterNext_value"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next._proof_4", "RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next._proof_5", "RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next._proof_6", "RectangularH3.EarlyTransport46.thirdPacketAddressData_of_allocations_next"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketPlan96Next.olean" ["RectangularH3.EarlyTransport46.physicalPacketPlan96_of_allocations_next._proof_1"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.address"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketPlan96Next.olean" ["RectangularH3.EarlyTransport46.physicalPacketPlan96_of_allocations_next._proof_2"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.origin"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketPlan96Next.olean" ["RectangularH3.EarlyTransport46.physicalPacketPlan96_of_allocations_next._proof_3"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketAddressDataNext.olean" ["RectangularH3.EarlyTransport46.ThirdPacketAddressDataNext.legal"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPacketPlan96Next.olean" ["RectangularH3.EarlyTransport46.physicalPacketPlan96_of_allocations_next._proof_4", "RectangularH3.EarlyTransport46.physicalPacketPlan96_of_allocations_next"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdPurePlanOfGroupedNext.olean" ["RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_1", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_3", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_4", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_5", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_6", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_10", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_2", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_7", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_8", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next._proof_9", "RectangularH3.EarlyTransport46.purePlans98_of_grouped_next"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyGroupedGate0411.olean" ["RectangularH3.Backwards107.grid_of_grouped_budget0411", "RectangularH3.Backwards107.grid_of_active_grouped_gate0411", "RectangularH3.Backwards107.valid_active_grouped0411._proof_1_1", "RectangularH3.Backwards107.valid_active_grouped0411"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/CyclicShiftNativeGate0338.olean" ["RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.ct", "RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.delivery", "RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.full", "RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.room", "RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.size", "RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.slot", "RectangularH3.EarlyTransport46.CyclicShiftNativeGate0338.total", "RectangularH3.EarlyTransport46.grid_of_cyclic_shift_native_gate0338._proof_1_1"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyCanonicalPurePhysical101.olean" ["RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan101._simp_1_1"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyPureSlotLists98.olean" ["RectangularH3.EarlyTransport46.pure_raw_middle_injective98"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyPureSlotPart99.olean" ["RectangularH3.EarlyTransport46.pure_actual_slot_lists99"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyPurePlanCompletion100.olean" ["RectangularH3.EarlyTransport46.grid_of_pure_physical_plan100"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/EarlyCanonicalPurePhysical101.olean" ["RectangularH3.EarlyTransport46.grid_of_canonical_pure_physical_plan101"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/OuterShiftBudget2033.olean" ["RectangularH3.EarlyTransport46.grid_of_outer_shift_budget2033._proof_1_1", "RectangularH3.EarlyTransport46.grid_of_outer_shift_budget2033._proof_1_2"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/ThirdCyclicShiftPlan102.olean" ["RectangularH3.EarlyTransport46.thirdCyclicShiftPlan102._proof_1", "RectangularH3.EarlyTransport46.third_rotate_legal102._proof_1_1", "RectangularH3.EarlyTransport46.third_rotate_legal102._proof_1_3", "RectangularH3.EarlyTransport46.third_rotate_legal102._proof_1_4", "RectangularH3.EarlyTransport46.third_rotate_legal102", "RectangularH3.EarlyTransport46.thirdCyclicShiftPlan102"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/OuterShiftBudget2033.olean" ["RectangularH3.EarlyTransport46.grid_of_outer_shift_budget2033"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/CyclicShiftNativeGate0338.olean" ["RectangularH3.EarlyTransport46.grid_of_cyclic_shift_native_gate0338", "RectangularH3.Backwards107.valid_cyclic_shift_native0338"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/Five812BinaryData0853.olean" ["RectangularH3.Five812Physical0853.B", "RectangularH3.Five812Physical0853.X", "RectangularH3.Five812Physical0853.Y", "RectangularH3.Five812Physical0853.Z"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/Five812XorGrid0853.olean" ["RectangularH3.Five812Physical0853.all_rows._proof_1_1", "RectangularH3.Five812Physical0853.all_rows._proof_1_9", "RectangularH3.Five812Physical0853.all_rows._proof_1_10", "RectangularH3.Five812Physical0853.all_rows._proof_1_11", "RectangularH3.Five812Physical0853.all_rows._proof_1_12", "RectangularH3.Five812Physical0853.all_rows._proof_1_13", "RectangularH3.Five812Physical0853.all_rows._proof_1_14", "RectangularH3.Five812Physical0853.all_rows._proof_1_2", "RectangularH3.Five812Physical0853.all_rows._proof_1_3", "RectangularH3.Five812Physical0853.all_rows._proof_1_4", "RectangularH3.Five812Physical0853.all_rows._proof_1_5", "RectangularH3.Five812Physical0853.all_rows._proof_1_6", "RectangularH3.Five812Physical0853.all_rows._proof_1_7", "RectangularH3.Five812Physical0853.all_rows._proof_1_8"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/Five812XorShard000853.olean" ["RectangularH3.Five812Physical0853.rows_00._proof_1", "RectangularH3.Five812Physical0853.rows_00._proof_1_1", "RectangularH3.Five812Physical0853.rows_00"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/Five812XorShard010853.olean" ["RectangularH3.Five812Physical0853.rows_01._proof_1", "RectangularH3.Five812Physical0853.rows_01._proof_1_1", "RectangularH3.Five812Physical0853.rows_01"]
run_cmd x2ReplayLight8001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/Five812XorShard020853.olean" ["RectangularH3.Five812Physical0853.rows_02._proof_1", "RectangularH3.Five812Physical0853.rows_02._proof_1_1"]
#print axioms RectangularH3.Five812Physical0853.rows_01
