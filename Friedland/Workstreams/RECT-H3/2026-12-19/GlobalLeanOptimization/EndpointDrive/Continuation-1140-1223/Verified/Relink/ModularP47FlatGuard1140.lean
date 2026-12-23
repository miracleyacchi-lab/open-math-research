module
public import ModularCase3aCut1140
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts
open Lean Elab Command
set_option Elab.async false

meta def x2ReplayP47Flat1140 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/FirstDeficitFullCapacity1059.olean" ["RectangularH3.Backwards107.generalFirstExcessAllHit1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/FirstDeficitAllCut/FirstDeficitAllCutP441059.olean" ["RectangularH3.Backwards107.scopeAfterFirstDeficitAll1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-early-1059/BalancedAll1059.olean" ["RectangularH3.Backwards107.balancedVariableHit1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/BalancedCut/BalancedCutP451059.olean" ["RectangularH3.Backwards107.scopeAfterBalancedVariable1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-small-1059/Stage/Five510Valid1059.olean" ["RectangularH3.Backwards107.five510Hit1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/Five510Cut/Five510CutP461059.olean" ["RectangularH3.Backwards107.scopeAfterFive5101059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-0711/Thin/ScopeRankTopIncrement0711.olean" ["RectangularH3.Backwards107.ScopeRankTopGuard0711", "RectangularH3.Backwards107.ScopeRankTopInputs0711"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1015/ScopeOnly/P40ExactCutList1015.olean" ["RectangularH3.Backwards107.p40ActualCutList1015", "RectangularH3.Backwards107.all_scope_fold_no_hit1015", "RectangularH3.Backwards107.all_scope_fold_iff_full_cap1015"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1015/ScopeOnly/P42ExactCutList1015.olean" ["RectangularH3.Backwards107.p42ActualCutList1015"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1015/ScopeOnly/P43RankTopScope1015.olean" ["RectangularH3.Backwards107.p43ActualCutList1015"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1015/ScopeOnly/P44RankTopScope1015.olean" ["RectangularH3.Backwards107.p44ActualCutList1015"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/ScopeOnly/P45RankTopScope1059.olean" ["RectangularH3.Backwards107.p45ActualCutList1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/ScopeOnly/P46RankTopScope1059.olean" ["RectangularH3.Backwards107.p46ActualCutList1059"]
run_cmd x2ReplayP47Flat1140 "/workspace/scratch/2ad3bf610b58/h3-root-1059/ScopeOnly/P47RankTopScope1059.olean" ["RectangularH3.Backwards107.p47ActualCutList1059", "RectangularH3.Backwards107.p47_scope_exact_fold1059", "RectangularH3.Backwards107.p47_scope_no_hit1059", "RectangularH3.Backwards107.p47_true_rank_top_scope_iff_no_hit1059", "RectangularH3.Backwards107.p47_direct_rank_top_guard_iff_no_hit1059", "RectangularH3.Backwards107.p47_no_first_excess1059"]
public section
namespace RectangularH3.Backwards107
def P47ModuleFlatInputs1140 : Prop :=
  ∀ a b c : ℕ, Strict a b c →
    c = smallRankHigh0225 a b (expected a b c) →
    (∀ H ∈ p47ActualCutList1059, ¬ H a b c) →
    GridSpan a b c (expected a b c)

theorem modular_p47_flat_guard_iff1140 :
    ScopeRankTopInputs0711 scopeAfterFive5101059 ↔ P47ModuleFlatInputs1140 := by
  constructor
  · intro h a b c hs ht hn
    exact h a b c hs ((p47_direct_rank_top_guard_iff_no_hit1059 hs).mpr ⟨ht, hn⟩)
  · intro h a b c hs hg
    obtain ⟨ht, hn⟩ := (p47_direct_rank_top_guard_iff_no_hit1059 hs).mp hg
    exact h a b c hs ht hn
#print axioms modular_p47_flat_guard_iff1140
#print axioms p47_scope_exact_fold1059
end RectangularH3.Backwards107
