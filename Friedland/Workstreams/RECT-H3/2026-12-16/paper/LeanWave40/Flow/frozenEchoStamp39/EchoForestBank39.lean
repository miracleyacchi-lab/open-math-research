import EchoForestSlots39
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.Sets

/-! The probe system can be stated with its free addresses alone.
All other labels are actual middle arms, indexed by the complement
in the product, so no huge list of empty cells needs to be stored. -/
namespace RectangularH3.Wide29.Forest39
noncomputable section
open scoped Classical
variable {E K W : Type} (σ : W → E × K)

abbrev Vacant := {z : E × K // z ∉ Set.range σ}

def arm : Vacant σ → E × K := Subtype.val

theorem active (e : E) (k : K) : free (arm σ) e k ↔ ∃ u, σ u=(e,k) := by
  constructor
  · intro h
    by_contra n
    exact h ⟨(e,k),n⟩ rfl
  rintro ⟨u,hu⟩ y h
  exact y.property ⟨u,hu.trans h.symm⟩

variable {σ} (hi : Function.Injective σ)

def bank : (W ⊕ Vacant σ) ≃ E × K :=
  (Equiv.sumCongr (Equiv.ofInjective σ hi) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun z => z ∈ Set.range σ))

theorem pick_zero {g : E → K → ℂ}
    (h : ∀ y, g (arm σ y).1 (arm σ y).2=0)
    (hz : ∀ u, g (σ u).1 (σ u).2=0) (e : E) (k : K) : g e k=0 := by
  by_cases a : (e,k) ∈ Set.range σ
  · obtain ⟨u,t⟩ := a
    have c := hz u
    rwa [t] at c
  exact h ⟨(e,k),a⟩

variable [Fintype E] [Fintype K] [Fintype W]
include hi

theorem bank_count :
    Fintype.card W + Fintype.card (Vacant σ)=Fintype.card E*Fintype.card K := by
  have e := Fintype.card_congr (bank hi)
  rwa [Fintype.card_sum,Fintype.card_prod] at e

theorem bank_sum (g : E → K → ℂ)
    (h : ∀ y, g (arm σ y).1 (arm σ y).2=0) :
    ∑ e, ∑ k, g e k=∑ u, g (σ u).1 (σ u).2 := by
  calc
    _ = ∑ z : E × K, g z.1 z.2 := (Fintype.sum_prod_type _).symm
    _ = ∑ z, g (bank hi z).1 (bank hi z).2 :=
      (Equiv.sum_comp (bank hi) (fun z => g z.1 z.2)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ u, g (σ u).1 (σ u).2)+(∑ y, g (arm σ y).1 (arm σ y).2)=_
      simp only [h,Finset.sum_const_zero,add_zero]

#print axioms active
#print axioms pick_zero
#print axioms bank_count
#print axioms bank_sum
end
end RectangularH3.Wide29.Forest39
