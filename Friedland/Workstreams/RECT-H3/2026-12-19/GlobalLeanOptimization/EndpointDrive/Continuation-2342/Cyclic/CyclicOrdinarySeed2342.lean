import CyclicCommonMatrix2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators

theorem ordinary_third_arm_any2342 {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (j : Fin r) (v : Fin c → ℂ) :
    pureCyclic2258 (x j) (y j) v ∈ LinearMap.range (tangentMatrix x y z).mulVecLin := by
  have H := (LinearMap.range (tangentMatrix x y z).mulVecLin).sum_mem
    (fun s (_ : s ∈ (Finset.univ : Finset (Fin c))) =>
      (LinearMap.range (tangentMatrix x y z).mulVecLin).smul_mem (v s)
        (tangent_column_mem2258 x y z (j, .inr (.inr s))))
  convert H using 1
  ext ⟨i,l,k⟩
  simp [pureCyclic2258, tangentMatrix, Pi.smul_apply, smul_eq_mul, mul_ite, mul_comm, mul_left_comm]

theorem ordinary_second_arm_any2342 {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (j : Fin r) (u : Fin b → ℂ) :
    pureCyclic2258 (x j) u (z j) ∈ LinearMap.range (tangentMatrix x y z).mulVecLin := by
  have H := (LinearMap.range (tangentMatrix x y z).mulVecLin).sum_mem
    (fun s (_ : s ∈ (Finset.univ : Finset (Fin b))) =>
      (LinearMap.range (tangentMatrix x y z).mulVecLin).smul_mem (u s)
        (tangent_column_mem2258 x y z (j, .inr (.inl s))))
  convert H using 1
  ext ⟨i,l,k⟩
  simp [pureCyclic2258, tangentMatrix, Pi.smul_apply, smul_eq_mul, mul_ite, mul_comm, mul_left_comm]

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (V : Fin 25 → G → Fin 25 → ℂ)

theorem cyclic_base_range_le2342 (t : RawCyclic2342 → ℂ) :
    LinearMap.range ((cyclicBaseMatrix2342 A center speed V).map (eval t)).mulVecLin ≤
      LinearMap.range ((cyclicCommonMatrix2342 A center speed V).map (eval t)).mulVecLin := by
  intro x hx
  obtain ⟨w,rfl⟩ := hx
  refine ⟨Sum.elim w (fun _ => 0),?_⟩
  funext q
  change (∑ j, eval t (cyclicCommonMatrix2342 A center speed V q j) * Sum.elim w (fun _ => 0) j) =
    ∑ j, eval t (cyclicBaseMatrix2342 A center speed V q j) * w j
  rw [Fintype.sum_sum_type]
  simp only [cyclicCommonMatrix2342, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]

omit [DecidableEq G] in
theorem cyclic_base_read2342 (t : RawCyclic2342 → ℂ) :
    (cyclicBaseMatrix2342 A center speed V).map (eval t) =
      tangentMatrix (cyclicX2342 A center speed V t)
        (fun p l => t (yi2342 p l)) (fun p l => t (zi2342 p l)) := by
  ext q j
  exact cyclic_base_eval2342 A center speed V t q j

#print axioms ordinary_third_arm_any2342
#print axioms ordinary_second_arm_any2342
#print axioms cyclic_base_range_le2342
#print axioms cyclic_base_read2342
end RectangularH3.G29OneTarget
