import SplitThirdSeat159
import EarlyCyclicPivotPlan97

namespace RectangularH3.SmallWide.Split159
open RectangularH3.Packet RectangularH3.EarlyTransport46 Centered.AmbientCharge Matrix
noncomputable section

variable {a r c : ℕ} {M : Fin a → ℕ}

def Exterior (roster : (Σ g,Fin (M g)) ≃ Fin r)
    (next : Equiv.Perm (Fin a)) (g : Fin a) :=
  {i : Fin r // (roster.symm i).1≠g ∧ (roster.symm i).1≠next.symm g}

/-- Exterior factors can be placed in prescribed receiver seats with the
cyclic heads retained. This is a local specialization, not a choice of
different common variables for different receiver certificates. -/
theorem specialize_cyclic_third_seats
    (roster : (Σ g,Fin (M g)) ≃ Fin r) (next : Equiv.Perm (Fin a))
    (noFix : ∀ g,next g≠g) (g : Fin a) (h : M g+M (next.symm g)≤c)
    (slot : Exterior roster next g → Fin (c-(M g+M (next.symm g)))) :
    ∃ (z : ListOf r c) (G : Matrix (Fin c) (Fin (c-(M g+M (next.symm g)))) ℂ),
      QuotientSplit (labelRows z (cyclicThirdLabel97 roster next g)) G ∧
      ∀ j, vecMul (z j.val) G=axis (slot j) := by
  let head : Fin (M g+M (next.symm g)) ↪ Fin r :=
    ⟨cyclicThirdLabel97 roster next g,cyclic_third_labels_inj97 roster next noFix g⟩
  let out : Exterior roster next g ↪ Fin r := ⟨Subtype.val,Subtype.val_injective⟩
  apply specialize_third_seats head out _ h slot
  intro l j eq
  change cyclicThirdLabel97 roster next g l=j.val at eq
  unfold cyclicThirdLabel97 at eq
  cases hk : finSumFinEquiv.symm l with
  | inl v =>
    rw [hk] at eq
    change roster ⟨g,v⟩=j.val at eq
    exact j.property.1 (by rw [← eq,roster.symm_apply_apply])
  | inr v =>
    rw [hk] at eq
    change roster ⟨next.symm g,v⟩=j.val at eq
    exact j.property.2 (by rw [← eq,roster.symm_apply_apply])

#print axioms specialize_cyclic_third_seats
end
end RectangularH3.SmallWide.Split159
