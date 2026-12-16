import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! Cauchy interpolation after clearing denominators.  The proof uses no
matrix algorithm and works for arbitrary finite source and target sets. -/
namespace RectangularH3.Packing
open Polynomial

theorem cauchy_kernel {I J : Type*} [Fintype I] [Fintype J]
    (u : I → ℂ) (v : J → ℂ) (hu : Function.Injective u) (hv : Function.Injective v)
    (hne : ∀ i j, v j + u i ≠ 0) (hc : Fintype.card I ≤ Fintype.card J)
    (w : I → ℂ) (hz : ∀ j, ∑ i, w i / (v j + u i) = 0) : ∀ i, w i = 0 := by
  classical
  intro i
  let Q (i : I) : ℂ[X] := ∏ k ∈ Finset.univ.erase i, (X - C (-u k))
  let P : ℂ[X] := ∑ i, C (w i) * Q i
  have hd (j : I) : (Q j).natDegree = Fintype.card I - 1 := by
    dsimp only [Q]
    rw [natDegree_finsetProd_X_sub_C_eq_card,Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ]
  have hep (j : J) (i : I) :
      (v j + u i) * (Q i).eval (v j) = ∏ k, (v j + u k) := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C,sub_neg_eq_add]
    exact Finset.mul_prod_erase (s := (Finset.univ : Finset I)) (fun k => v j + u k)
      (Finset.mem_univ i)
  have hP : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hv
    · intro j
      have he (i : I) : w i * (Q i).eval (v j) =
          (w i / (v j + u i)) * (∏ k, (v j + u k)) := by
        rw [← hep j i]
        rw [← mul_assoc, div_mul_cancel₀ _ (hne i j)]
      simp only [P,eval_finsetSum,eval_mul,eval_C,he,← Finset.sum_mul,hz,zero_mul]
    · have hdp : P.natDegree ≤ Fintype.card I - 1 := by
        apply natDegree_sum_le_of_forall_le
        intro k _
        exact (natDegree_C_mul_le _ _).trans_eq (hd k)
      have hN : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      omega
  have he (j : I) : (Q j).eval (-u i) =
      if j = i then ∏ k ∈ Finset.univ.erase i, (u k - u i) else 0 := by
    by_cases h : j = i
    · subst j
      simp only [Q,if_true,eval_prod,eval_sub,eval_X,eval_C]
      exact Finset.prod_congr rfl (fun _ _ => by ring)
    · simp only [Q,if_neg h,eval_prod,eval_sub,eval_X,eval_C,sub_neg_eq_add]
      refine Finset.prod_eq_zero (i := i) (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩) ?_
      simp
  have hw := congrArg (eval (-u i)) hP
  simp only [P,eval_finsetSum,eval_mul,eval_C,eval_zero,he,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at hw
  exact (mul_eq_zero.mp hw).resolve_right (Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hk).1 (hu he)))

#print axioms cauchy_kernel
end RectangularH3.Packing
