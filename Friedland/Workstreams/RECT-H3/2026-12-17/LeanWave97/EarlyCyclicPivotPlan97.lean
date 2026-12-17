import CenteredPlanGrid106
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact FIRST_GAP §1 owner/evaluation lists in the common ambient chart.
The evaluation coordinate is included in every full-pivot block. -/
namespace RectangularH3.EarlyTransport46
open Matrix
open Centered.AmbientCharge

variable {a r : ℕ} {M : Fin a → ℕ}

def cyclicPivotLabel97 (roster : (Σ g, Fin (M g)) ≃ Fin r) (g : Fin a) :
    Fin (M g) ↪ Fin r :=
  (Function.Embedding.sigmaMk g).trans roster.toEmbedding

noncomputable def cyclicPivotFirst97 (roster : (Σ g, Fin (M g)) ≃ Fin r) :
    Packet.ListOf r a := fun i => Pi.single (roster.symm i).1 1

noncomputable def cyclicPivotFull97 (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) :
    Packet.ListOf r a := fun i => Pi.single (next (roster.symm i).1) 1

def CyclicPivotIndex97 (M : Fin a → ℕ) := Σ g, Fin (M g) × Fin (M g)

noncomputable def cyclicPivotPlan97
    (roster : (Σ g, Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (s : Fin r → ℂ) (hs : Function.Injective s) :
    Packet.Plan (CyclicPivotIndex97 M) (cyclicPivotFirst97 roster) (cyclicPivotFull97 roster next) s where
  eval q := roster ⟨q.1,q.2.1⟩
  mid q := roster ⟨q.1,q.2.2⟩
  owner q := by simp [cyclicPivotFirst97]
  dest q := by simp [cyclicPivotFull97]
  slope q := by
    by_cases h : roster ⟨q.1,q.2.2⟩ = roster ⟨q.1,q.2.1⟩
    · exact Or.inl h
    · exact Or.inr (fun e => h (hs e))

def cyclicThirdLabel97 (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (g : Fin a) :
    Fin (M g + M (next.symm g)) → Fin r := fun i =>
  Sum.elim (cyclicPivotLabel97 roster g) (cyclicPivotLabel97 roster (next.symm g))
    (finSumFinEquiv.symm i)

theorem cyclic_third_labels_inj97 (roster : (Σ g, Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (noFix : ∀ g, next g ≠ g) (g : Fin a) :
    Function.Injective (cyclicThirdLabel97 roster next g) := by
  have hne : g ≠ next.symm g := by
    intro he
    exact noFix g ((congrArg next he).trans (next.apply_symm_apply g))
  have hp : Function.Injective
      (Sum.elim (cyclicPivotLabel97 roster g) (cyclicPivotLabel97 roster (next.symm g))) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl ((cyclicPivotLabel97 roster g).injective h)
    · exact (hne (congrArg Sigma.fst (roster.injective h))).elim
    · exact (hne (congrArg Sigma.fst (roster.injective h)).symm).elim
    · exact congrArg Sum.inr ((cyclicPivotLabel97 roster (next.symm g)).injective h)
  exact hp.comp finSumFinEquiv.symm.injective

#print axioms cyclicPivotPlan97
#print axioms cyclic_third_labels_inj97
end RectangularH3.EarlyTransport46
