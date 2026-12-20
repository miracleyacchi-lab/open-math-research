import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RectangularH3.FirstAxes.SixOne

open scoped BigOperators Matrix
open Matrix Polynomial

/-- The two sets of labels are unrelated finite types but have the same
size. Nonzero pole weights merely scale columns. -/
theorem cauchy_d1_zero
    {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (u : I → K) (v w : J → K)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcross : ∀ i j, v j ≠ u i) (hw : ∀ j, w j ≠ 0)
    (hcard : Fintype.card I = Fintype.card J) (z : J → K)
    (hz : ∀ i, (∑ j, (w j / (v j - u i))*z j) = 0) :
    z = 0 := by
  classical
  funext j₀
  let F (j : J) : Polynomial K := C (v j) - X
  let L (j : J) : Finset J := Finset.univ.erase j
  let p : Polynomial K :=
    ∑ j, C (w j * z j) * ∏ l ∈ L j, F l
  have hF (j : J) : (F j).natDegree ≤ 1 := by
    exact (natDegree_sub_le (C (v j)) X).trans (by simp)
  have hpdeg : p.natDegree ≤ Fintype.card J - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    calc
      _ ≤ (C (w j * z j)).natDegree + (∏ l ∈ L j, F l).natDegree :=
        natDegree_mul_le
      _ ≤ 0 + ∑ l ∈ L j, (F l).natDegree := by
        simp only [natDegree_C, zero_add]
        exact natDegree_prod_le (L j) F
      _ ≤ Fintype.card J - 1 := by
        calc
          0 + ∑ l ∈ L j, (F l).natDegree ≤ 0 + ∑ _l ∈ L j, 1 :=
            Nat.add_le_add_left (Finset.sum_le_sum fun l _ => hF l) 0
          _ = Fintype.card J - 1 := by simp [L, Finset.card_erase_of_mem]
  have heval (i : I) : p.eval (u i) = 0 := by
    let T : K := ∏ j, (v j - u i)
    calc
      p.eval (u i) = ∑ j, (w j * z j) * ∏ l ∈ L j, (v l - u i) := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_prod, F, Polynomial.eval_sub, Polynomial.eval_X]
      _ = T * (∑ j, (w j/(v j-u i))*z j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hT : T = (v j - u i) * ∏ l ∈ L j, (v l - u i) :=
          (Finset.mul_prod_erase Finset.univ (fun l => v l-u i)
            (Finset.mem_univ j)).symm
        rw [hT]
        field_simp [sub_ne_zero.mpr (hcross i j)]
      _ = 0 := by rw [hz, mul_zero]
  have hdegree : p.natDegree < Fintype.card I := by
    rw [hcard]
    have hj : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
    omega
  have hp : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hu heval hdegree
  have he : (w j₀ * z j₀) * ∏ l ∈ L j₀, (v l - v j₀) = 0 := by
    have h := congrArg (Polynomial.eval (v j₀)) hp
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, F, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_zero] at h
    rw [Finset.sum_eq_single j₀] at h
    · exact h
    · intro j _ hj
      have hmem : j₀ ∈ L j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
      have hz' : (∏ l ∈ L j, (v l-v j₀)) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      simp [hz']
    · simp
  have hprod : (∏ l ∈ L j₀, (v l-v j₀)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l h
    exact sub_ne_zero.mpr (fun hh => (Finset.mem_erase.mp h).1 (hv hh))
  change z j₀ = 0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hprod)).resolve_left (hw j₀)

/-- Same kernel statement in the orientation of the ordinary/derivative
minor: evaluation labels are rows and the chosen exterior labels are columns. -/
theorem cauchy_d1_mulVec_injective
    {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (u : I → K) (v w : J → K)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hcross : ∀ i j, v j ≠ u i) (hw : ∀ j, w j ≠ 0)
    (hcard : Fintype.card I = Fintype.card J) :
    Function.Injective (Matrix.of (fun i j => w j / (v j-u i))).mulVec := by
  let M : Matrix I J K := Matrix.of (fun i j => w j / (v j-u i))
  intro x y h
  have hz : M.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  apply sub_eq_zero.mp
  apply cauchy_d1_zero u v w hu hv hcross hw hcard
  intro i
  exact congrFun hz i

#print axioms cauchy_d1_zero
#print axioms cauchy_d1_mulVec_injective
end RectangularH3.FirstAxes.SixOne
