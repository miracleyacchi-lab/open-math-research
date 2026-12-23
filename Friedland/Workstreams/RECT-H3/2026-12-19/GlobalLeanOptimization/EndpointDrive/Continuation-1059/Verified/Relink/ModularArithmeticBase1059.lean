module
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
meta import Lean.Elab.Command
meta import Lean.AddDecl
meta import Lean.Util.FoldConsts

open Lean Elab Command
set_option Elab.async false

meta def x2Replay1059 (path : String) (selected : List String) : CommandElabM Unit := do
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

run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/Coverage.olean" ["RectangularH3.L", "RectangularH3.Upper", "RectangularH3.Strict", "RectangularH3.Strict.first", "RectangularH3.Strict.ordered₁", "RectangularH3.Strict.ordered₂", "RectangularH3.Strict.upper"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/Target.olean" ["RectangularH3.expected"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/StrictRankRange0143.olean" ["RectangularH3.strict_rank_range0143._proof_1_1", "RectangularH3.strict_rank_range0143._proof_1_10", "RectangularH3.strict_rank_range0143._proof_1_11", "RectangularH3.strict_rank_range0143._proof_1_12", "RectangularH3.strict_rank_range0143._proof_1_13", "RectangularH3.strict_rank_range0143._proof_1_2", "RectangularH3.strict_rank_range0143._proof_1_3", "RectangularH3.strict_rank_range0143._proof_1_4", "RectangularH3.strict_rank_range0143._proof_1_5", "RectangularH3.strict_rank_range0143._proof_1_6", "RectangularH3.strict_rank_range0143._proof_1_7", "RectangularH3.strict_rank_range0143._proof_1_8", "RectangularH3.strict_rank_range0143._proof_1_9", "RectangularH3.strict_rank_range0143"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/ThirdOfficialAfterRestored387Ends.olean" ["RectangularH3.Backwards107.Scope", "RectangularH3.Backwards107.Cap"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.smallRankHigh0225", "RectangularH3.Backwards107.rank_top_cap_any0225._proof_1_1", "RectangularH3.Backwards107.rank_top_cap_any0225._proof_1_2", "RectangularH3.Backwards107.rank_top_cap_any0225._proof_1_3"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/Plateau.olean" ["RectangularH3.ceil_eq_iff._proof_1_1", "RectangularH3.ceil_eq_iff._proof_1_2", "RectangularH3.ceil_eq_iff._proof_1_3", "RectangularH3.ceil_eq_iff", "RectangularH3.critical_plateau._proof_1_1", "RectangularH3.critical_plateau._proof_1_2", "RectangularH3.critical_plateau._proof_1_3", "RectangularH3.critical_plateau._proof_1_4", "RectangularH3.critical_plateau._proof_1_5", "RectangularH3.critical_plateau._proof_1_6", "RectangularH3.critical_plateau._proof_1_7", "RectangularH3.critical_plateau"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/SmallDeficitPlateau0143.olean" ["RectangularH3.small_deficit_plateau_interval0143._proof_1_1", "RectangularH3.small_deficit_plateau_interval0143._proof_1_2", "RectangularH3.small_deficit_plateau_interval0143._proof_1_3", "RectangularH3.small_deficit_plateau_interval0143._proof_1_4", "RectangularH3.small_deficit_plateau_interval0143._proof_1_5", "RectangularH3.small_deficit_plateau_interval0143._proof_1_6", "RectangularH3.small_deficit_plateau_interval0143"]
run_cmd x2Replay1059 "/workspace/scratch/2ad3bf610b58/h3-root-0853/Five812Fresh/FreshFinal/objects/SmallDeficitCanonical0225.olean" ["RectangularH3.Backwards107.rank_top_cap_any0225"]
#print axioms RectangularH3.strict_rank_range0143
#print axioms RectangularH3.Backwards107.rank_top_cap_any0225
