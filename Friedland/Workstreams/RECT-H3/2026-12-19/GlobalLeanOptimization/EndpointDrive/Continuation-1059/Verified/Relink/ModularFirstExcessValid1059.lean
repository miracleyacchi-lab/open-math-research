module
public import ModularScopeConsumer1059
public import Lean.Elab.Tactic.Decide
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayValid1059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortValid1015.olean" ["RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_1", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_10", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_11", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_12", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_13", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_2", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_3", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_4", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_5", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_6", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_7", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_8", "RectangularH3.Backwards107.grid_general_first_excess_short1015._proof_1_9"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalGeneric.olean" ["RectangularH3.Nodal.Ann"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GaleCells.olean" ["RectangularH3.Gale.GaleDirect"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/DirectAxes.olean" ["RectangularH3.Packing.ann_relabel"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/OddSecondOverlap1000.olean" ["RectangularH3.Gale.gale_relabel"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalGeneric.olean" ["RectangularH3.Nodal.ann_zero"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GalePeriodTransport2258.olean" ["RectangularH3.Gale.gale_subset2258"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ContactOpen.olean" ["RectangularH3.Contact.Generic", "RectangularH3.Contact.Generic.nonempty", "RectangularH3.Contact.generic_forall", "RectangularH3.Contact.Generic.mono", "RectangularH3.Contact.generic_surjective"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ContactColumns.olean" ["RectangularH3.Contact.mulVec_injective_iff_transpose_surjective", "RectangularH3.Contact.generic_injective"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GaleCells.olean" ["RectangularH3.Gale.GaleRow", "RectangularH3.Gale.test.match_1", "RectangularH3.Gale.test.match_3", "RectangularH3.Gale.test.match_5"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalGeneric.olean" ["RectangularH3.Nodal.Vars"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GaleCells.olean" ["RectangularH3.Gale.test", "RectangularH3.Gale.test_iff.match_1_1", "RectangularH3.Gale.test_kernel", "RectangularH3.Gale.test_iff", "RectangularH3.Gale.generic_gale._simp_1_1", "RectangularH3.Gale.generic_gale.match_1_3", "RectangularH3.Gale.generic_gale"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GaleBlocks.olean" ["RectangularH3.Gale.common_gale_blocks"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ContactOpen.olean" ["RectangularH3.Contact.Generic.and"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PaperGaleCompleteRows1920.olean" ["RectangularH3.Gale.exists_full_gale_of_gale1920._simp_1_7", "RectangularH3.Gale.exists_full_gale_of_gale1920.match_1_1", "RectangularH3.Gale.exists_full_gale_of_gale1920.match_1_3", "RectangularH3.Gale.exists_full_gale_of_gale1920.match_1_5", "RectangularH3.Gale.exists_full_gale_of_gale1920"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PaperGaleFullRows1920.olean" ["RectangularH3.Gale.complexSpan_of_full_gale1920._proof_1_1"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalDual.olean" ["RectangularH3.Nodal.Dual", "RectangularH3.Nodal.mix", "RectangularH3.Nodal.mix.eq_1"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ProjectedTangent.olean" ["RectangularH3.ArmIndex"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalDual.olean" ["RectangularH3.Nodal.dual_equations._simp_1_1", "RectangularH3.Nodal.dual_equations._simp_1_3"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ProjectedTangent.olean" ["RectangularH3.TensorIndex", "RectangularH3.tangentMatrix.match_1", "RectangularH3.tangentMatrix.match_3", "RectangularH3.tangentMatrix.match_5", "RectangularH3.tangentMatrix"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalDual.olean" ["RectangularH3.Nodal.dual_equations", "RectangularH3.Nodal.span_of_dual.match_1_1"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/ProjectedTangent.olean" ["RectangularH3.tangentMatrix_action", "RectangularH3.complexSpan_of_tangent_matrix"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/NodalDual.olean" ["RectangularH3.Nodal.span_of_dual"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PaperGaleFullRows1920.olean" ["RectangularH3.Gale.complexSpan_of_full_gale1920", "RectangularH3.Gale.grid_of_full_gale1920"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/PaperGaleCompleteRows1920.olean" ["RectangularH3.Gale.grid_of_gale1920._proof_1_1", "RectangularH3.Gale.grid_of_gale1920"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GalePeriodTransport2258.olean" ["RectangularH3.Gale.move_gale_witness2258"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GaleUniformPeriod2258.olean" ["_private.GaleUniformPeriod2258.0.RectangularH3.Gale.placeEntry2258", "_private.GaleUniformPeriod2258.0.RectangularH3.Gale.sigma_repack2258", "RectangularH3.Gale.grid_of_gale_uniform_period2258"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Expanded1015.olean" ["RectangularH3.Four.S1.expandedLabel._proof_1", "RectangularH3.Four.S1.expandedLabel._proof_2", "RectangularH3.Four.S1.expandedLabel"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Rows0933.olean" ["RectangularH3.Four.S1.cubic"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Actual0933.olean" ["RectangularH3.Four.S1.pairX._proof_1"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Rows0933.olean" ["RectangularH3.Four.S1.quad"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Actual0933.olean" ["RectangularH3.Four.S1.pairX"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Rows0933.olean" ["RectangularH3.Four.S1.dot"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Actual0933.olean" ["RectangularH3.Four.S1.pairY.match_1", "RectangularH3.Four.S1.pairY"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Extra1015.olean" ["RectangularH3.Four.S1.extra_radial1015", "RectangularH3.Four.S1.extra_selected1015", "RectangularH3.Four.S1.extra_test1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Rows0933.olean" ["RectangularH3.Four.S1.moment", "RectangularH3.Four.S1.cubic_dot", "RectangularH3.Four.S1.dot_sub_left", "RectangularH3.Four.S1.quad_dot", "RectangularH3.Four.S1.moment_line_of_three0933"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Extra1015.olean" ["RectangularH3.Four.S1.extra_star_moment1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Rows0933.olean" ["RectangularH3.Four.S1.cubic_moment", "RectangularH3.Four.S1.dot_scale_right"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Extra1015.olean" ["RectangularH3.Four.S1.extra_star_zero1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Rows0933.olean" ["RectangularH3.Four.S1.quad_moment"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Actual0933.olean" ["RectangularH3.Four.S1.radial_eq0933", "RectangularH3.Four.S1.selected_row_zero0933", "RectangularH3.Four.S1.selected_test0933", "RectangularH3.Four.S1.selected_last_zero0933", "RectangularH3.Four.S1.selected_ann_support0933", "RectangularH3.Four.S1.selected_gale0933"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/FourS1Expanded1015.olean" ["_private.FourS1Expanded1015.0.RectangularH3.Four.S1.moment_four1015", "RectangularH3.Four.S1.selected_expanded_gale1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1Expanded1015.olean" ["RectangularH3.GeneralS1.exists_expanded_gale1015._proof_1_1", "RectangularH3.GeneralS1.exists_expanded_gale1015._proof_1_2"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralS1Actual1015.olean" ["RectangularH3.GeneralS1.extendX"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1Expanded1015.olean" ["RectangularH3.GeneralS1.liftSelected._proof_1", "RectangularH3.GeneralS1.liftSelected"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-root-1015/GeneralS1Fresh/FreshFinal/objects/GeneralS1Actual1015.olean" ["RectangularH3.GeneralS1.ownerY.match_1", "RectangularH3.GeneralS1.ownerY"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1Expanded1015.olean" ["_private.GeneralS1Expanded1015.0.RectangularH3.GeneralS1.lift_dot1015", "RectangularH3.GeneralS1.lift_ann1015", "RectangularH3.GeneralS1.lift_ann_last_zero1015._proof_1_2", "RectangularH3.GeneralS1.lift_ann_last_zero1015", "RectangularH3.GeneralS1.lift_gale1015", "RectangularH3.GeneralS1.exists_expanded_gale1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortGrid1015.olean" ["RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_1", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_10", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_2", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_3", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_4", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_5", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_6", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_7", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_8", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015._proof_1_9"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/PeriodPartition1015.olean" ["RectangularH3.GeneralS1.period_partition1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortGrid1015.olean" ["_private.GeneralS1ShortGrid1015.0.RectangularH3.GeneralS1.rotate_val1015._proof_1_1", "_private.GeneralS1ShortGrid1015.0.RectangularH3.GeneralS1.rotate_val1015._proof_1_2", "_private.GeneralS1ShortGrid1015.0.RectangularH3.GeneralS1.rotate_val1015._proof_1_3", "_private.GeneralS1ShortGrid1015.0.RectangularH3.GeneralS1.rotate_val1015", "RectangularH3.GeneralS1.grid_general_first_excess_capacity1015"]
run_cmd x2ReplayValid1059 "/workspace/scratch/2ad3bf610b58/h3-small-1015/Stage/GeneralS1ShortValid1015.olean" ["RectangularH3.Backwards107.grid_general_first_excess_short1015", "RectangularH3.Backwards107.valid_general_first_excess_short1015"]
#print axioms RectangularH3.Backwards107.valid_general_first_excess_short1015
