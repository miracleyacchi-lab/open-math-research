module
public import ModularRecentGroup041140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayRecent051140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510BinaryData1059.olean" ["RectangularH3.Five510Physical1059.Z"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorGrid1059.olean" ["RectangularH3.Five510Physical1059.all_rows._proof_1_1", "RectangularH3.Five510Physical1059.all_rows._proof_1_2", "RectangularH3.Five510Physical1059.all_rows._proof_1_3", "RectangularH3.Five510Physical1059.all_rows._proof_1_4", "RectangularH3.Five510Physical1059.all_rows._proof_1_5", "RectangularH3.Five510Physical1059.all_rows._proof_1_6", "RectangularH3.Five510Physical1059.all_rows._proof_1_7", "RectangularH3.Five510Physical1059.all_rows._proof_1_8"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorShard001059.olean" ["RectangularH3.Five510Physical1059.rows_00._proof_1"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SparseTangentPacked2033.olean" ["RectangularH3.SparseTangentPacked2033.rowId"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/Packed5Core.olean" ["RectangularH3.Packed5.Tree.casesOn", "RectangularH3.Packed5.Tree.at.match_1", "RectangularH3.Packed5.Tree.below", "RectangularH3.Packed5.Tree.at._f", "RectangularH3.Packed5.Tree.brecOn.go", "RectangularH3.Packed5.Tree.brecOn", "RectangularH3.Packed5.Tree.at"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SparseTangentPacked2033.olean" ["RectangularH3.SparseTangentPacked2033.colId"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SparseTangentXor0258.olean" ["RectangularH3.SparseTangentXor0258.arm", "RectangularH3.SparseTangentXor0258.wide", "RectangularH3.SparseTangentXor0258.checkRow"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorShard001059.olean" ["RectangularH3.Five510Physical1059.rows_00._proof_1_1", "RectangularH3.Five510Physical1059.rows_00"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorShard011059.olean" ["RectangularH3.Five510Physical1059.rows_01._proof_1", "RectangularH3.Five510Physical1059.rows_01._proof_1_1", "RectangularH3.Five510Physical1059.rows_01"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorShard021059.olean" ["RectangularH3.Five510Physical1059.rows_02._proof_1", "RectangularH3.Five510Physical1059.rows_02._proof_1_1", "RectangularH3.Five510Physical1059.rows_02"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorGrid1059.olean" ["RectangularH3.Five510Physical1059.all_rows"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SparseTangentXor0258.olean" ["RectangularH3.SparseTangentXor0258.bf", "RectangularH3.SparseTangentXor0258.bf.eq_1", "RectangularH3.SparseTangentXor0258.grid_of_xor._simp_1_3", "RectangularH3.SparseTangentXor0258.response", "RectangularH3.SparseTangentXor0258.wide.eq_1"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SmallModGrid.olean" ["RectangularH3.grid_of_mod_tangent_of_modulus_le.match_1_1"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/ModularLift.olean" ["RectangularH3.int_det_nonzero_of_mod", "RectangularH3.int_matrix_surjective_of_mod_rightInverse", "RectangularH3.int_matrix_surjective_of_mod"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/ProjectedTangent.olean" ["RectangularH3.tangentMatrix_map"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SmallModGrid.olean" ["RectangularH3.grid_of_mod_tangent_of_modulus_le"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SparseTangentXor0258.olean" ["_private.SparseTangentXor0258.0.RectangularH3.SparseTangentXor0258.bf_xor", "_private.SparseTangentXor0258.0.RectangularH3.SparseTangentXor0258.arm_bf", "_private.SparseTangentXor0258.0.RectangularH3.SparseTangentXor0258.bf_fold", "RectangularH3.SparseTangentXor0258.grid_of_xor"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510XorGrid1059.olean" ["RectangularH3.Five510Physical1059.grid_5_5_10_1059"]
run_cmd x2ReplayRecent051140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510Valid1059.olean" ["RectangularH3.Backwards107.valid_five510_1059"]
#print axioms RectangularH3.Backwards107.valid_five510_1059
