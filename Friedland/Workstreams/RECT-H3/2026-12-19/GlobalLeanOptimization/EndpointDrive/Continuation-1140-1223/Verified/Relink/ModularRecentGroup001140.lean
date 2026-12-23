module
public import ModularHigherCut1140
public import ModularP47FlatGuard1140
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2ReplayRecent001140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FirstDeficitBridge1059.olean" ["RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_1", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_10", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_11", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_12", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_13", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_14", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_15", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_16", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_17", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_18", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_19", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_2", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_3", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_4", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_5", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_6", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_7", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_8", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059._proof_1_9", "RectangularH3.Backwards107.first_deficit_exact_rank_top1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FirstDeficitFullCapacity1059.olean" ["RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_1", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_10", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_11", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_12", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_13", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_2", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_3", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_4", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_5", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_6", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_7", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_8", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059._proof_1_9", "RectangularH3.Backwards107.first_deficit_full_capacity_nat1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.RankStepRecovery0225", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_1", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_2", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_3", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_4", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_5", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_6", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_7", "RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225._proof_1_8", "RectangularH3.Backwards107.span_at_of_grid0225"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SmallDeficitPlateau0143.olean" ["RectangularH3.small_deficit_rank_plateau_endpoint0143._proof_1_1", "RectangularH3.small_deficit_rank_plateau_endpoint0143._proof_1_2", "RectangularH3.small_deficit_rank_plateau_endpoint0143._proof_1_3", "RectangularH3.small_deficit_rank_plateau_endpoint0143"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.grid_from_rank_top_under_cuts0225"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FirstDeficitFullCapacity1059.olean" ["RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_1", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_10", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_2", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_3", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_4", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_5", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_6", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_7", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_8", "RectangularH3.Backwards107.grid_general_first_excess_all1059._proof_1_9"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.rank_step_recovery_full0225"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1BentProfiles1059.olean" ["RectangularH3.GeneralS1.ExtraProfile1059._proof_1", "RectangularH3.GeneralS1.ExtraProfile1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1Actual1015.olean" ["RectangularH3.GeneralS1.OwnerSupport"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1BentGale1059.olean" ["RectangularH3.GeneralS1.bentLabels1059._proof_1", "RectangularH3.GeneralS1.bentLabels1059._proof_5", "RectangularH3.GeneralS1.bentLabels1059._proof_2", "RectangularH3.GeneralS1.bentLabels1059._proof_6", "RectangularH3.GeneralS1.bentLabels1059._proof_3", "RectangularH3.GeneralS1.bentLabels1059._proof_4", "RectangularH3.GeneralS1.bentLabels1059._proof_7", "RectangularH3.GeneralS1.bentLabels1059", "RectangularH3.GeneralS1.bent_gale1059._proof_1", "RectangularH3.GeneralS1.bent_gale1059._proof_2"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1Actual1015.olean" ["RectangularH3.GeneralS1.gale_of_owner_support1015"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1BentGale1059.olean" ["RectangularH3.GeneralS1.bent_gale1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1Bent1059.olean" ["RectangularH3.GeneralS1.bentX", "RectangularH3.GeneralS1.bent_radial1059", "RectangularH3.GeneralS1.bent_selected1059", "RectangularH3.GeneralS1.bent_star_recurrence1059._proof_1_1", "RectangularH3.GeneralS1.bent_star_recurrence1059", "RectangularH3.GeneralS1.bent_column_zero1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1BentProfiles1059.olean" ["RectangularH3.GeneralS1.bent_extra_profile1059._proof_1"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1Bent1059.olean" ["RectangularH3.GeneralS1.bent_dot_old1059", "RectangularH3.GeneralS1.bent_restrict_ann1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1BentProfiles1059.olean" ["RectangularH3.GeneralS1.bent_extra_profile1059", "RectangularH3.GeneralS1.bent_owner_support1059._proof_1", "RectangularH3.GeneralS1.bent_owner_support1059", "RectangularH3.GeneralS1.exists_bent_profiles1059._proof_1", "RectangularH3.GeneralS1.exists_bent_profiles1059._proof_1_1", "RectangularH3.GeneralS1.exists_bent_profiles1059._proof_1_2", "RectangularH3.GeneralS1.exists_bent_profiles1059._proof_1_3", "RectangularH3.GeneralS1.exists_bent_profiles1059._proof_1_4", "RectangularH3.GeneralS1.exists_bent_profiles1059._proof_2", "RectangularH3.GeneralS1.exists_bent_profiles1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1BentGale1059.olean" ["RectangularH3.GeneralS1.exists_bent_gale1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/GeneralS1FullCapacity1059.olean" ["RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_1", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_10", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_2", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_3", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_4", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_5", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_6", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_7", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_8", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059._proof_1_9", "_private.GeneralS1FullCapacity1059.0.RectangularH3.GeneralS1.rotate_val1059._proof_1_1", "_private.GeneralS1FullCapacity1059.0.RectangularH3.GeneralS1.rotate_val1059._proof_1_2", "_private.GeneralS1FullCapacity1059.0.RectangularH3.GeneralS1.rotate_val1059._proof_1_3", "_private.GeneralS1FullCapacity1059.0.RectangularH3.GeneralS1.rotate_val1059", "RectangularH3.GeneralS1.grid_general_first_excess_full_capacity1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/FirstDeficitFullCapacity1059.olean" ["RectangularH3.Backwards107.grid_general_first_excess_all1059", "RectangularH3.Backwards107.valid_general_first_excess_all1059"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedAll1059.olean" ["RectangularH3.Backwards107.variable_balanced_all_grid1059._proof_1_1", "RectangularH3.Backwards107.variable_balanced_all_grid1059._proof_1_2", "RectangularH3.Backwards107.variable_balanced_all_grid1059._proof_1_3", "RectangularH3.Backwards107.variable_balanced_all_grid1059._proof_1_4"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/VariableActiveRank1015.olean" ["RectangularH3.Backwards107.variable_active_rank1015._proof_1_1", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_2", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_3", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_4", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_5", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_6", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_7", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_8", "RectangularH3.Backwards107.variable_active_rank1015._proof_1_9"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/EarlyRoundingExact0058.olean" ["RectangularH3.early_rounding_exact0058._proof_1_1", "RectangularH3.early_rounding_exact0058._proof_1_10", "RectangularH3.early_rounding_exact0058._proof_1_11", "RectangularH3.early_rounding_exact0058._proof_1_12", "RectangularH3.early_rounding_exact0058._proof_1_13", "RectangularH3.early_rounding_exact0058._proof_1_14", "RectangularH3.early_rounding_exact0058._proof_1_15", "RectangularH3.early_rounding_exact0058._proof_1_16", "RectangularH3.early_rounding_exact0058._proof_1_2", "RectangularH3.early_rounding_exact0058._proof_1_3", "RectangularH3.early_rounding_exact0058._proof_1_4", "RectangularH3.early_rounding_exact0058._proof_1_5", "RectangularH3.early_rounding_exact0058._proof_1_6", "RectangularH3.early_rounding_exact0058._proof_1_7", "RectangularH3.early_rounding_exact0058._proof_1_8", "RectangularH3.early_rounding_exact0058._proof_1_9", "RectangularH3.early_rounding_exact0058"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/VariableActiveRank1015.olean" ["RectangularH3.Backwards107.variable_active_rank1015"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedOne1059.olean" ["RectangularH3.Backwards107.variable_balanced_one_grid1059._proof_1_1"]
run_cmd x2ReplayRecent001140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedFresh/FreshFinal/objects/BalancedRoster1059.olean" ["RectangularH3.Backwards107.variable_balanced_grid_of_roster1059._proof_1_1"]
#print axioms RectangularH3.Backwards107.variable_active_rank1015
