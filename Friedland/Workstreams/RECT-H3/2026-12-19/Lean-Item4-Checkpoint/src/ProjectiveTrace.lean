import ProjectiveLocal

/-! Eliminate the last anchor coordinate by the genuine trace relation
from PROJECTIVE_RECORD §2. No estimate for auxiliary spaces is used. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section

variable {K A T U D : Type*} [Field K] [Fintype A] [Fintype T] [Fintype U] [Fintype D]

theorem trace_identity (F : Matrix D (A ⊕ T) K) (x : U → A ⊕ T → K) (v : U → D → K)
    (hp : ∀ u, ∑ d, v u d * (F *ᵥ x u) d = 0) :
    (∑ a, phi F x v (.inr a)) +
      (∑ t, ∑ d, phi F x v (.inl (t,d)) * F d (.inr t)) = 0 := by
  let f (j : A ⊕ T) (d : D) (u : U) := x u j * v u d * F d j
  have hu (u : U) : ∑ d, ∑ j, f j d u = 0 := by
    rw [← hp u]
    apply Finset.sum_congr rfl
    intro d _
    rw [mulVec_apply_eq_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]
    rw [mul_comm (x u j),mul_assoc,mul_comm (x u j)]
  calc
    _ = ∑ j, ∑ d, ∑ u, f j d u := by
      rw [Fintype.sum_sum_type]
      simp only [phi,Sum.elim_inr,Sum.elim_inl,Finset.sum_mul,f]
    _ = ∑ d, ∑ j, ∑ u, f j d u := Finset.sum_comm
    _ = ∑ d, ∑ u, ∑ j, f j d u := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = ∑ u, ∑ d, ∑ j, f j d u := Finset.sum_comm
    _ = 0 := by simp only [hu,Finset.sum_const_zero]

theorem erase_anchor (F : Matrix D (A ⊕ T) K) (x : U → A ⊕ T → K) (v : U → D → K)
    (hp : ∀ u, ∑ d, v u d * (F *ᵥ x u) d = 0)
    (a₀ : A)
    (ha : ∀ a, a ≠ a₀ → phi F x v (.inr a) = 0)
    (ht : ∀ t d, phi F x v (.inl (t,d)) = 0) : phi F x v = 0 := by
  have hz := trace_identity F x v hp
  simp only [ht,zero_mul,Finset.sum_const_zero,add_zero] at hz
  rw [Finset.sum_eq_single a₀ (fun a _ h => ha a h)
    (by intro h; exact (h (Finset.mem_univ _)).elim)] at hz
  funext j
  rcases j with ⟨t,d⟩|a
  · exact ht t d
  · by_cases he : a = a₀
    · subst a
      exact hz
    exact ha a he

#print axioms erase_anchor
end
end RectangularH3.Projective
