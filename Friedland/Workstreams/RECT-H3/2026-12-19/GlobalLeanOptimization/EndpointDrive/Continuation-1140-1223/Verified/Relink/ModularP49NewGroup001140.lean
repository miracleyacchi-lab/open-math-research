module
public import ModularP47RemainingValids1140
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayP49New001140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/objects/BalancedExact1140.olean" ["RectangularH3.Backwards107.balancedExactHit1140", "RectangularH3.Backwards107.variable_balanced_exact_grid1140._proof_1_1", "RectangularH3.Backwards107.variable_balanced_exact_grid1140", "RectangularH3.Backwards107.valid_balanced_exact1140"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r7/FourB9Valid1059.olean" ["RectangularH3.Backwards107.fourB9C15MultirowHit1059", "RectangularH3.Backwards107.valid_four_b9_c15_multirow1059._proof_1_1"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourB9Schedule1059.olean" ["RectangularH3.Four.Multirow.BB1059", "RectangularH3.Four.Multirow.JJ1059", "RectangularH3.Four.Multirow.RR1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9SharedRaw1059.olean" ["RectangularH3.Four.Multirow.RawFull1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourB9Schedule1059.olean" ["RectangularH3.Four.Multirow.crossIndex1059._proof_1", "RectangularH3.Four.Multirow.owner1059._proof_1", "RectangularH3.Four.Multirow.crossIndex1059", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.crossIndex_inj1059._proof_1_1", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.crossIndex_inj1059", "RectangularH3.Four.Multirow.crossFive1059._proof_1", "RectangularH3.Four.Multirow.crossFive1059", "RectangularH3.Four.Multirow.crossPairIndex1059._proof_1", "RectangularH3.Four.Multirow.crossPairIndex1059", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.crossPairIndex_inj1059._proof_1_1", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.crossPairIndex_inj1059", "RectangularH3.Four.Multirow.crossTwo1059._proof_1", "RectangularH3.Four.Multirow.crossTwo1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourBlockCross1059.olean" ["RectangularH3.Four.Multirow.gammaForeign1059._proof_1", "RectangularH3.Four.Multirow.gammaForeign1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourB9Schedule1059.olean" ["RectangularH3.Four.Multirow.native1059._proof_1", "RectangularH3.Four.Multirow.native1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9SharedRaw1059.olean" ["RectangularH3.Four.Multirow.allLocalTests1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9LocalToFull1059.olean" ["RectangularH3.Four.Multirow.b9_full_gale1059.match_1_1"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9SharedRaw1059.olean" ["RectangularH3.Four.Multirow.RawLocal1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourB9Schedule1059.olean" ["RectangularH3.Four.Multirow.owner1059", "RectangularH3.Four.Multirow.crossFive_foreign1059._proof_1_1", "RectangularH3.Four.Multirow.crossFive_foreign1059", "RectangularH3.Four.Multirow.crossTwo_foreign1059._proof_1_1", "RectangularH3.Four.Multirow.crossTwo_foreign1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r2/FourBlockRadial1059.olean" ["RectangularH3.Four.Multirow.xNative1059", "RectangularH3.Four.Multirow.yNative1059", "RectangularH3.Four.Multirow.radial1059", "RectangularH3.Four.Multirow.radial_reconstruct1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourBlockCross1059.olean" ["RectangularH3.Four.Multirow.xForeign1059", "RectangularH3.Four.Multirow.cross_five_two_rows1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourForeignWitness1059.olean" ["RectangularH3.Four.Multirow.foreign_five_masked_witness1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r4/FourBlockCrossTwo1059.olean" ["RectangularH3.Four.Multirow.cross_two_one_row1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourForeignWitness1059.olean" ["RectangularH3.Four.Multirow.foreign_two_masked_witness1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r2/FourMaskedGale1059.olean" ["RectangularH3.Four.Multirow.generic_embedding1059", "RectangularH3.Four.Multirow.generic_gale_masked1059.match_1_1", "RectangularH3.Four.Multirow.maskVar1059.match_1", "RectangularH3.Four.Multirow.maskEval1059", "RectangularH3.Four.Multirow.maskVar1059", "RectangularH3.Four.Multirow.maskTest1059", "RectangularH3.Four.Multirow.maskTest_eval1059", "RectangularH3.Four.Multirow.generic_gale_masked1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9SharedRaw1059.olean" ["RectangularH3.Four.Multirow.localX1059", "RectangularH3.Four.Multirow.localY1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourB9Schedule1059.olean" ["RectangularH3.Four.Multirow.native_owner1059._proof_1_1", "RectangularH3.Four.Multirow.native_owner1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r2/FourNativeWitness1059.olean" ["RectangularH3.Four.Multirow.xCoord1059", "RectangularH3.Four.Multirow.yCoord1059", "RectangularH3.Four.Multirow.native_single_masked_witness1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9SharedRaw1059.olean" ["RectangularH3.Four.Multirow.rawBlockEmbed1059.match_1", "RectangularH3.Four.Multirow.rawBlockEmbed1059.match_3", "RectangularH3.Four.Multirow.rawBlockEmbed1059._proof_1", "RectangularH3.Four.Multirow.rawBlockEmbed1059", "RectangularH3.Four.Multirow.rawX1059", "RectangularH3.Four.Multirow.rawY1059", "RectangularH3.Four.Multirow.b9_local_common_raw1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r3/FourB9Schedule1059.olean" ["RectangularH3.Four.Multirow.crossFive_cover1059._proof_1_1", "RectangularH3.Four.Multirow.crossFive_cover1059", "RectangularH3.Four.Multirow.crossTwo_cover1059._proof_1_1", "RectangularH3.Four.Multirow.crossTwo_cover1059", "RectangularH3.Four.Multirow.gammaInt1059", "RectangularH3.Four.Multirow.gammaI1059", "RectangularH3.Four.Multirow.gamma1059", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.gamma_five_I_match1059._proof_1_1", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.gamma_five_I_match1059", "RectangularH3.Four.Multirow.gamma_five_match1059", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.gamma_two_I_match1059._proof_1_1", "_private.FourB9Schedule1059.0.RectangularH3.Four.Multirow.gamma_two_I_match1059", "RectangularH3.Four.Multirow.gamma_two_match1059", "RectangularH3.Four.Multirow.gamma_two_zero_off1059._proof_1_1", "RectangularH3.Four.Multirow.gamma_two_zero_off1059", "RectangularH3.Four.Multirow.gamma_wrong_period1059", "RectangularH3.Four.Multirow.native_cover1059._proof_1_1", "RectangularH3.Four.Multirow.native_cover1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9LocalGale1059.olean" ["RectangularH3.Four.Multirow.b9_one_block_gale1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r5/FourB9LocalToFull1059.olean" ["RectangularH3.Four.Multirow.masked_sum1059", "RectangularH3.Four.Multirow.block_ann_of_full1059", "RectangularH3.Four.Multirow.b9_full_gale1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r7/FourB9Grid1059.olean" ["RectangularH3.Four.Multirow.grid_four_b9_c15_multirow1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-four-1059/Geometry-r7/FourB9Valid1059.olean" ["RectangularH3.Backwards107.valid_four_b9_c15_multirow1059"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/BalancedExactFresh/FreshFinal/BalancedExactCutP471140.olean" ["RectangularH3.Backwards107.scopeAfterBalancedExact1140"]
run_cmd x2ReplayP49New001140 "/workspace/scratch/2ad3bf610b58/h3-root-1140/FourB9Cut/FourB9CutP481140.olean" ["RectangularH3.Backwards107.scopeAfterFourB9C151140"]
#print axioms RectangularH3.Backwards107.valid_four_b9_c15_multirow1059
