import P43RankTopScope1015
open Lean Elab Command
set_option Elab.async false

/-- Select only named declarations and their missing dependencies from
already accepted small source objects. Every declaration is registered by
the existing checked replay kernel; no geometry module import or new axiom. -/
def replayEarlyProofTerms1015 (paths : List String) (targets : List String) : CommandElabM Unit := do
  let data ← paths.mapM (fun p => do
    let (d, reg) ← liftIO <| Lean.readModuleData ⟨p⟩
    pure (p,d,reg))
  let mut queue := targets
  for _ in [:120] do
    if queue.isEmpty then break
    let mut next : List String := []
    for n in queue do
      let some (path, ci) := data.findSome? (fun (p,d,_) =>
        (d.constants.find? (fun x => x.name.toString == n)).map (fun c => (p,c)))
        | throwError "missing original early proof declaration {n}"
      if (← getEnv).contains ci.name then
        let some k := (← getEnv).find? ci.name | throwError "existing declaration absent"
        unless k.type == ci.type && k.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
          throwError "existing declaration changed: {n}"
      else
        let env ← getEnv
        let missing := ci.getUsedConstantsAsSet.toList.filter (fun n => !env.contains n)
        if missing.isEmpty then
          x2Replay1015 path [n]
        else
          next := missing.map Name.toString ++ [n] ++ next
    queue := next.eraseDups
  unless queue.isEmpty do throwError "unresolved early proof dependencies {queue}"

run_cmd (replayEarlyProofTerms1015 [
  "/workspace/scratch/2ad3bf610b58/h3-root-0933/FourS1Fresh/FreshFinal/objects/EarlyRoundingExact0058.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-0933/EvenT5GenericShape0933.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/VariableActiveBudget1015.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/VariableActiveRank1015.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/VariableActiveZero1015.olean",
  "/workspace/scratch/2ad3bf610b58/h3-early-1015/OuterVariableRank1015.olean"
] ["RectangularH3.Backwards107.variable_active_zero_hit1015",
   "RectangularH3.Backwards107.outer_variable_rank1015"])

namespace RectangularH3.Backwards107
theorem p43_variable_zero_no_scope1015 {a m p t s : ℕ}
    (ha : 7≤a) (hp : p≤1) (ht : 6≤t) (ht' : t≤2*a-6)
    (hs : 2*p+t=4*s)
    (hm : a*t*(2*a-4+t)+4*(a*a)≤m) :
    ¬scopeAfterGeneralFirstExcess1015 a (2*m+p) (2*m+p+a-2+t) := by
  intro h
  have hp39 : scopeAfterFive8120853 a (2*m+p) (2*m+p+a-2+t) := h.1.1.1.1
  have hp37 : scopeAfterFive10140812 a (2*m+p) (2*m+p+a-2+t) := hp39.1.1
  have hp29 : scopeAfterActiveShift0338 a (2*m+p) (2*m+p+a-2+t) :=
    hp37.1.1.1.1.1.1.1.1
  exact hp29.2.2 (variable_active_zero_hit1015 ha hp ht ht' hs hm)


/-- Exact actual P43 exclusion of the OUTER residue-zero subregion. -/
theorem p43_outer_variable_zero_no_scope1015 {a m p t s : ℕ}
    (ha : 25≤a) (ha' : a≤47) (hp : p≤1)
    (hb : 400*a≤2*m+p) (ht : 6≤t) (ht' : t≤8)
    (hs : 2*p+t=4*s) :
    ¬scopeAfterGeneralFirstExcess1015 a (2*m+p) (2*m+p+a-2+t) := by
  intro h
  obtain ⟨hm,hr⟩ := outer_variable_rank1015 ha ha' hp hb ht ht'
  have hp39 : scopeAfterFive8120853 a (2*m+p) (2*m+p+a-2+t) := h.1.1.1.1
  have hp37 : scopeAfterFive10140812 a (2*m+p) (2*m+p+a-2+t) := hp39.1.1
  have hp29 : scopeAfterActiveShift0338 a (2*m+p) (2*m+p+a-2+t) :=
    hp37.1.1.1.1.1.1.1.1
  exact hp29.2.2 (variable_active_zero_hit_of_rank1015 (by omega) hp ht
    (by omega) hs hm hr)

#print axioms p43_outer_variable_zero_no_scope1015
#print axioms p43_variable_zero_no_scope1015
end RectangularH3.Backwards107
