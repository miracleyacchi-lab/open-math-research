module
public import ModularRecentGroup031140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayRecent041140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EvenT5GenericShape0933.olean" ["RectangularH3.EarlyTransport46.EvenT5.perm._proof_16", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_8", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_9", "RectangularH3.EarlyTransport46.EvenT5.perm._proof_17", "RectangularH3.EarlyTransport46.EvenT5.perm"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedOne1059.olean" ["RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_14", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_15", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_16", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_17", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_18", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_19", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_2", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_3", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_5", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_6", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_7", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_8", "RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059._proof_1_9"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EvenT5GenericShape0933.olean" ["RectangularH3.EarlyTransport46.EvenT5.legal._proof_1", "RectangularH3.EarlyTransport46.EvenT5.legal._proof_1_1", "RectangularH3.EarlyTransport46.EvenT5.legal._proof_1_2", "RectangularH3.EarlyTransport46.EvenT5.legal._proof_1_3", "RectangularH3.EarlyTransport46.EvenT5.legal._proof_1_4", "RectangularH3.EarlyTransport46.EvenT5.legal._proof_1_5", "RectangularH3.EarlyTransport46.EvenT5.legal._proof_1_6", "_private.EvenT5GenericShape0933.0.RectangularH3.EarlyTransport46.EvenT5.next_val._proof_1_1", "_private.EvenT5GenericShape0933.0.RectangularH3.EarlyTransport46.EvenT5.next_val._proof_1_2", "_private.EvenT5GenericShape0933.0.RectangularH3.EarlyTransport46.EvenT5.next_val._proof_1_3", "_private.EvenT5GenericShape0933.0.RectangularH3.EarlyTransport46.EvenT5.next_val", "RectangularH3.EarlyTransport46.EvenT5.legal", "RectangularH3.EarlyTransport46.EvenT5.pay._proof_1_1", "RectangularH3.EarlyTransport46.EvenT5.pay._proof_1_2", "RectangularH3.EarlyTransport46.EvenT5.pay._proof_1_3", "RectangularH3.EarlyTransport46.EvenT5.pay._proof_1_4", "RectangularH3.EarlyTransport46.EvenT5.pay._proof_1_5", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_1", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_10", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_11", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_2", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_3", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_4", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_5", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_6", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_7", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_8", "RectangularH3.EarlyTransport46.EvenT5.u_pair._proof_1_9", "RectangularH3.EarlyTransport46.EvenT5.u_pair", "RectangularH3.EarlyTransport46.EvenT5.u_prev._proof_1_1", "RectangularH3.EarlyTransport46.EvenT5.u_prev._proof_1_2", "RectangularH3.EarlyTransport46.EvenT5.u_prev._proof_1_3", "RectangularH3.EarlyTransport46.EvenT5.u_prev", "RectangularH3.EarlyTransport46.EvenT5.pay", "RectangularH3.EarlyTransport46.EvenT5.u_bounds._proof_1_1", "RectangularH3.EarlyTransport46.EvenT5.u_bounds._proof_1_2", "RectangularH3.EarlyTransport46.EvenT5.u_bounds", "RectangularH3.EarlyTransport46.EvenT5.u_sum._proof_1_1", "RectangularH3.EarlyTransport46.EvenT5.u_sum._proof_1_2", "_private.EvenT5GenericShape0933.0.RectangularH3.EarlyTransport46.EvenT5.bump_even_sum", "RectangularH3.EarlyTransport46.EvenT5.u_sum"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedOne1059.olean" ["RectangularH3.Backwards107.variable_balanced_one_grid_of_rank1059", "RectangularH3.Backwards107.variable_balanced_one_grid1059"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedThree1059.olean" ["RectangularH3.Backwards107.variable_balanced_three_grid1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_10", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_11", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_12", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_13", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_14", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_5", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_15", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_16", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_17", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_18", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_19", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_2", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_20", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_21", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_22", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_23", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_24", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_25", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_26", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_27", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_28", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_29", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_3", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_30", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_4", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_6", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_7", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_8", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059._proof_1_9", "_private.BalancedThree1059.0.RectangularH3.Backwards107.next_val_variable_three1059._proof_1_1", "_private.BalancedThree1059.0.RectangularH3.Backwards107.next_val_variable_three1059._proof_1_2", "_private.BalancedThree1059.0.RectangularH3.Backwards107.next_val_variable_three1059._proof_1_3", "_private.BalancedThree1059.0.RectangularH3.Backwards107.next_val_variable_three1059", "RectangularH3.Backwards107.variable_balanced_three_grid_of_rank1059", "RectangularH3.Backwards107.variable_balanced_three_grid1059"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedTwo1059.olean" ["RectangularH3.Backwards107.variable_balanced_two_grid1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_10", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_11", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_12", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_13", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_14", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_15", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_16", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_17", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_18", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_19", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_2", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_3", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_4", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_5", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_6", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_7", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_8", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059._proof_1_9", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.alternating_count1059._proof_1_1", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.alternating_count1059._proof_1_2", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.alternating_count1059", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.next_val_variable_two1059._proof_1_1", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.next_val_variable_two1059._proof_1_2", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.next_val_variable_two1059._proof_1_3", "_private.BalancedTwo1059.0.RectangularH3.Backwards107.next_val_variable_two1059", "RectangularH3.Backwards107.variable_balanced_two_grid_of_rank1059", "RectangularH3.Backwards107.variable_balanced_two_grid1059"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedZero1059.olean" ["RectangularH3.Backwards107.variable_balanced_zero_grid1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_2", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_3", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_4", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_5", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_6", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_7", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_8", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059._proof_1_9", "RectangularH3.Backwards107.variable_balanced_zero_grid_of_rank1059", "RectangularH3.Backwards107.variable_balanced_zero_grid1059"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedAll1059.olean" ["RectangularH3.Backwards107.variable_balanced_all_grid1059", "RectangularH3.Backwards107.valid_balanced_variable1059"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Packed5Core.olean" ["RectangularH3.Packed5.Tree"]
run_cmd x2ReplayRecent041140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510BinaryData1059.olean" ["RectangularH3.Five510Physical1059.B", "RectangularH3.Five510Physical1059.X", "RectangularH3.Five510Physical1059.Y"]
#print axioms RectangularH3.Backwards107.valid_balanced_variable1059
