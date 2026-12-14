import UpBoth
import Mathlib
/-!
OMA statement guard (trusted; tools/check.sh inserts this file right after a submission's imports).

  #oma_guard <kind> <solution> <target> [args]

checks, from the environment alone, that the submitted theorem proves the catalogued statement. No term is
elaborated, so nothing the submission declares (instances, coercions, section variables, shadowing names, unification
hints) can take part: the expected type is built from constants, and the kernel type-checks the closed declaration
`theorem _ : <expected> := @<solution>.{us}` under a fixed budget of heartbeats. Every name is absolute and exact
(no namespace or `open` applies); names are identifiers, escaped with «» where Lean needs it.

  kind      proof | disproof | value <placeholder> | reduction [<H1> <H2> ...]
  target    `@X`: the statement is the TYPE of constant X (catalogue theorems, `type_of% @X`)
            `X` : the statement is the proposition X itself (a step target)

Expected type: proof `S`, disproof `¬ S`, value `<placeholder> = OMA.answer → S`, reduction `H1 → ... → S`,
where S is the statement. The target (and a placeholder) must come from an imported module, never from the file.
The kind is an identifier, not a keyword: the command adds no token but `#oma_guard` to the submission's grammar.
-/
-- scoped: nothing here may change how the submission that follows resolves its names
section
open Lean Elab Command

syntax (name := omaGuardCmd) "#oma_guard " ident ident "@"? ident (ppSpace ident)* : command

/-- The kernel's budget for the comparison: a fixed one, whatever `set_option … in` wraps the command. -/
private def omaGuardOpts : Options :=
  maxRecDepth.set (maxHeartbeats.set {} 200000) 512

private def omaFind (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  match env.find? n with
  | some c => pure c
  | none => throwError "OMA guard: unknown constant {n}"

private def omaImported (env : Environment) (c : ConstantInfo) : CommandElabM Unit := do
  if (env.getModuleIdxFor? c.name).isNone then
    throwError "OMA guard: {c.name} is declared in this file, not the catalogue's"

/-- Universe parameters in order of first occurrence (how Lean names and orders a theorem's own). -/
private def omaLevelOrder (e : Expr) : List Name :=
  (collectLevelParams {} e).params.toList

private def omaPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (omaPerms xs).flatMap fun l => (List.range (l.length + 1)).map fun i => l.take i ++ x :: l.drop i

/-- Kernel-check a declaration under the fixed budget, without adding it: `none` if it type-checks. -/
private def omaKernelCheck (env : Environment) (decl : Declaration) : Option Kernel.Exception :=
  match Kernel.Environment.addDecl env.toKernelEnv omaGuardOpts decl with
  | .ok _ => none
  | .error e => some e

private def omaBudget : Option Kernel.Exception → Bool
  | some .deterministicTimeout | some .excessiveMemory | some .deepRecursion | some .interrupted => true
  | _ => false

@[command_elab omaGuardCmd] def elabOmaGuard : CommandElab := fun stx => do
  let env ← getEnv
  let kind := stx[1].getId.toString
  let sol := stx[2].getId
  let isType := !stx[3].isNone
  let tgt := stx[4].getId
  let rest := stx[5].getArgs.toList.map (·.getId)
  let s ← omaFind env sol
  unless s matches .thmInfo _ do throwError "OMA guard: {s.name} is not a theorem"
  let us := s.levelParams.map Level.param
  let t ← omaFind env tgt
  omaImported env t
  -- the statement: the target's type (`@X`) or the target itself (a Prop constant), over the target's universes
  let S := if isType then t.type else mkConst t.name (t.levelParams.map Level.param)
  unless t.levelParams.length == s.levelParams.length do
    throwError "OMA guard: {s.name} has universe parameters {s.levelParams}, the statement {t.levelParams}"
  -- what goes around the statement, built (and the value's answer checked) once
  let wrap : Expr → Expr ← match kind, rest with
    | "proof", [] => pure id
    | "disproof", [] => pure mkNot
    | "value", [ph] => do
        let p ← omaFind env ph
        omaImported env p
        let a ← omaFind env `OMA.answer
        unless p.levelParams.isEmpty && a.levelParams.isEmpty do
          throwError "OMA guard: universe polymorphic value"
        -- `def _ : <placeholder's type> := OMA.answer`, checked by the kernel like the rest
        let dv : DefinitionVal :=
          { name := Name.mkNum `_oma_guard 1, levelParams := [], type := p.type, value := mkConst a.name,
            hints := .opaque, safety := .safe }
        let r := omaKernelCheck env (.defnDecl dv)
        if omaBudget r then throwError "OMA guard: the kernel ran out of budget checking OMA.answer's type"
        if r.isSome then throwError "OMA guard: OMA.answer must have the placeholder's type {p.type}"
        let lvl ← liftTermElabM <| Meta.getLevel p.type
        pure fun S => mkForall `h .default (mkApp3 (mkConst ``Eq [lvl]) p.type (mkConst p.name) (mkConst a.name)) S
    | "reduction", hs => do
        let mut cs : Array Name := #[]
        for h in hs do
          let c ← omaFind env h
          unless c.levelParams.isEmpty do throwError "OMA guard: universe polymorphic hypothesis {c.name}"
          cs := cs.push c.name
        pure fun S => cs.foldr (fun c e => mkForall `h .default (mkConst c) e) S
    | _, _ => throwError "OMA guard: bad command"
  -- The statement's universe parameters must map one-to-one onto the solution's. The renaming that matches their
  -- orders of first occurrence in the two types is the likely one (Lean orders undeclared parameters its own way), so
  -- it is tried first; then, for at most 5 parameters, every other one, stopping at the first that type-checks.
  let tOrder := omaLevelOrder t.type ++ t.levelParams.filter (!(omaLevelOrder t.type).contains ·)
  let sOrder := omaLevelOrder s.type ++ s.levelParams.filter (!(omaLevelOrder s.type).contains ·)
  let firstFor := t.levelParams.map fun n => Level.param (sOrder.getD (tOrder.idxOf n) n)
  let others := if us.length ≤ 5 then (omaPerms us).filter (· != firstFor) else []
  let mut last : Option Kernel.Exception := none
  for ls in firstFor :: others do
    let expected := wrap (S.instantiateLevelParams t.levelParams ls)
    -- `theorem _ : <expected> := @<solution>.{us}`, checked and dropped
    let tv : TheoremVal :=
      { name := Name.mkNum `_oma_guard 0, levelParams := s.levelParams, type := expected, value := mkConst s.name us }
    let r := omaKernelCheck env (.thmDecl tv)
    if r.isNone then
      logInfo m!"OMA guard: ok"
      return
    if omaBudget r then
      throwError "OMA guard: the kernel ran out of budget comparing {s.name} with the catalogued statement"
    last := r
  match last with
  | some (.declTypeMismatch ..) | none =>
      throwError "OMA guard: {s.name} does not have the catalogued statement's type"
  | some _ => throwError "OMA guard: the kernel could not check {s.name} against the catalogued statement"

end


open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2

/- The two small axes have uniform constructions. The next six axes use
   width anchors. Higher axes use a different, bounded set of exceptions. -/

def H1 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    (a = 3 ∨ a = 4) →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

def H2 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    (8 ≤ a ∧ a ≤ 13) →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

def H3 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    14 ≤ a →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro hs hm hl a m ha hw hc hx h5 h6 h7
  by_cases e : a = 3 ∨ a = 4
  · exact hs a m ha hw hc hx h5 h6 h7 e
  by_cases f : 14 ≤ a
  · exact hl a m ha hw hc hx h5 h6 h7 f
  · exact hm a m ha hw hc hx h5 h6 h7 (by omega)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2

#oma_guard reduction OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.main OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H1 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.H3
#print axioms OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R2.main


open scoped Nat BigOperators
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2

/- Partition by the two Euclidean quotients and the capacity of the
   residual path space. The last two cases have different repair charts. -/

def H1 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (c=b+1 ∨ u/k≠v/j ∨ (u%k)*(j-v%j)≤r) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H2 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ u/k=0) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H3 : Prop :=
  ∀ b c : ℕ, 5 ≤ b → b < c → c < 2*(b-1) →
    let r := 3*b*c ⌈/⌉ (3+b+c-2)
    let u := 2*b-r
    let k := 2*r-3*b
    let v := r-c
    let j := 3*c-2*r
    (b+1<c ∧ u/k=v/j ∧ r<(u%k)*(j-v%j) ∧ 0<u/k) →
    let D := 2*(3*b*c)+1
    ∃ x : Fin r → Fin 3 → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin 3 → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin 3 → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 := by
  intro h₁ h₂ h₃ b c hb hs hc
  let r := 3*b*c ⌈/⌉ (3+b+c-2)
  let u := 2*b-r
  let k := 2*r-3*b
  let v := r-c
  let j := 3*c-2*r
  by_cases h : c=b+1 ∨ u/k≠v/j ∨ (u%k)*(j-v%j)≤r
  · exact h₁ b c hb hs hc h
  push Not at h
  by_cases hq : u/k=0
  · exact h₂ b c hb hs hc ⟨by omega,h.2.1,h.2.2,hq⟩
  · exact h₃ b c hb hs hc ⟨by omega,h.2.1,h.2.2,Nat.pos_of_ne_zero hq⟩

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2

#oma_guard reduction OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.main OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H1 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H2 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3
#print axioms OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.main
