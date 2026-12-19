import CoreFanContactBorder340

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

theorem actual_hessian_eval340 {a b c r : ℕ}
    (i : Fin r) (x : Arm293 a b c r → ℂ)
    (g : Fiber293 a b c → ℂ) (u w : PairArm300 a b → ℂ) :
    (((hessianPoly300 i (fun p => C (g p))).map (eval x)) *ᵥ u) ⬝ᵥ w =
      ∑ j : Fin a, ∑ k : Fin b, ∑ l : Fin c,
        ((w (.inl j) * u (.inr k) + u (.inl j) * w (.inr k)) *
          x (i,.inr (.inr l))) * g ((j,k),l) := by
  simp only [dotProduct,Matrix.mulVec,Fintype.sum_sum_type,Matrix.map_apply,
    hessianPoly300,Matrix.of_apply,map_zero,map_sum,map_mul,eval_C,eval_X,zero_mul,
    Finset.sum_const_zero,zero_add,add_zero,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

#print axioms actual_hessian_eval340
end
end RectangularH3.FortyEight.SmallWide
