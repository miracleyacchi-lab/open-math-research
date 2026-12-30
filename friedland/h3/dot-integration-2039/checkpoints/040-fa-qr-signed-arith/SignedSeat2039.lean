import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

/-!
Exact integer/subset part of the original V24 Lemma7.35:
only a subset of all outside points is used when cells < outside.
No geometry asserted here.
-/
namespace FAHall2039
open scoped BigOperators
set_option Elab.async false

/-- General unrounded receiver budget.  C is K_g ell_g, N is the true
outside count, reserved is the number of already assigned outside marks,
and sent is the number of genuine transfer arms. -/
theorem flexibleSeat2039 {C N reserved sent : ℕ}
    (fit : reserved+sent≤C) (enough : C≤N+sent) :
    reserved≤N ∧ C-(reserved+sent)≤N-reserved ∧
      reserved+(C-(reserved+sent))≤N := by
  omega

/-- Use the original signed expression C-N+slack, never the saturated
intermediate C-N. -/
theorem signedDemand2039 {C N slack : ℕ}
    (h : N≤C+slack) :
    (C+slack-N)+N=C+slack :=
  Nat.sub_add_cancel h

theorem signedSeat2039 {C N slack reserved : ℕ}
    (h : N≤C+slack) (fit : reserved+(C+slack-N)≤C) :
    reserved≤N ∧ C-(reserved+(C+slack-N))≤N-reserved ∧
      reserved+(C-(reserved+(C+slack-N)))≤N := by
  have z := signedDemand2039 h
  apply flexibleSeat2039 fit
  omega

/-- The origin of the demands is true conservation, not independently
taking positive parts of signed differences. -/
theorem signedDemand_total2039 {I : Type} [DecidableEq I]
    (s : Finset I) (C N slack D : I→ℕ)
    (eq : ∀ g ∈ s, D g+N g=C g+slack g) :
    (∑ g ∈ s,D g)+(∑ g ∈ s,N g)=
      (∑ g ∈ s,C g)+(∑ g ∈ s,slack g) := by
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl eq

/-- Add the exact number of used outside marks to a reservation, without
requiring a bijection onto all outside marks. -/
theorem fillOutsideSubset2039 {O : Type} [Fintype O]
    {s e : ℕ} (pin : Fin s ↪ O) (cap:s+e≤Fintype.card O) :
    ∃ fill : Fin e ↪ O, ∀ j i, fill j ≠ pin i := by
  classical
  let U := {x : O // x∉Set.range pin}
  have cardU : Fintype.card U = Fintype.card O-s := by
    dsimp [U]
    rw [Fintype.card_subtype_compl (fun x : O=>x∈Set.range pin)]
    simp only [Fintype.card_range,Fintype.card_fin]
  have h:e≤Fintype.card U := by rw [cardU];omega
  let f : Fin e ↪ U := (Fin.castLEEmb h).trans (Fintype.equivFin U).symm.toEmbedding
  let g : U ↪ O := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨f.trans g,?_⟩
  intro j i he
  exact (f j).property ⟨i,he.symm⟩

#print axioms flexibleSeat2039
#print axioms signedDemand2039
#print axioms signedSeat2039
#print axioms signedDemand_total2039
#print axioms fillOutsideSubset2039
end FAHall2039
