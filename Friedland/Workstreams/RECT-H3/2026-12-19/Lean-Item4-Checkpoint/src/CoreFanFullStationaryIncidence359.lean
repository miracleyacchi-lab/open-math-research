import CoreFanFullStationaryLiteral357

namespace RectangularH3.FortyEight.SmallWide
open Matrix
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Exact coordinate-level linearization of all three arms of the literal
incidence. The third arm requires both the lifted tensor to annihilate the
marked products and each pair velocity to annihilate the entire support. -/
theorem literal_incidence_linearized359 {a b c r : ℕ} (m v : Mark293 a b c r)
    (T S : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (h₁ : ∀ (i : Fin r) (j : Fin a), (∑ k : Fin b, ∑ l : Fin c,
      (v.y i k * m.z i l * T (j,k) l +
       m.y i k * v.z i l * T (j,k) l + m.y i k * m.z i l * S (j,k) l)) = 0)
    (h₂ : ∀ (i : Fin r) (k : Fin b), (∑ j : Fin a, ∑ l : Fin c,
      (v.x i j * m.z i l * T (j,k) l +
       m.x i j * v.z i l * T (j,k) l + m.x i j * m.z i l * S (j,k) l)) = 0)
    (h₃ : ∀ (i : Fin r) (l : Fin c), (∑ j : Fin a, ∑ k : Fin b,
      (v.x i j * m.y i k * T (j,k) l +
       m.x i j * v.y i k * T (j,k) l + m.x i j * m.y i k * S (j,k) l)) = 0) :
    literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2) +
      literalJac293 m *ᵥ (fun p => S p.1 p.2)=0 := by
  classical
  funext p
  rcases p with ⟨i,j|k|l⟩
  · simp only [Pi.add_apply,Pi.zero_apply,Matrix.mulVec,dotProduct,literalJacVelocity357,
      literalJac293,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,zero_mul]
    rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp),
      Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
    simp only [if_true]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (h₁ i j)
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [Pi.add_apply,Pi.zero_apply,Matrix.mulVec,dotProduct,literalJacVelocity357,
      literalJac293,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,zero_mul]
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (h₂ i k)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp),
      Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
    simp only [if_true]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [Pi.add_apply,Pi.zero_apply,Matrix.mulVec,dotProduct,literalJacVelocity357,
      literalJac293,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,zero_mul]
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (h₃ i l)
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single l (fun l' _ hl' => by simp [Ne.symm hl']) (by simp),
      Finset.sum_eq_single l (fun l' _ hl' => by simp [Ne.symm hl']) (by simp)]
    simp only [if_true]
    ring

#print axioms literal_incidence_linearized359
end
end RectangularH3.FortyEight.SmallWide
