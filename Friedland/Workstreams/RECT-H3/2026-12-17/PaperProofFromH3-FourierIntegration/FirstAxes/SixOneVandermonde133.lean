import SixOneBinExact132
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! Actual polynomial-part and coefficient-extraction realization of G49A §1.1. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {m : ℕ}

def knotProduct (t : Fin m → F) : Polynomial F :=
  ∏ i, (X - C (t i))

def topValue (H : Polynomial F) (m s : ℕ) (x : F) : F :=
  ∑ j ∈ Finset.range (s+1), H.coeff (m-s+j) * x^j

def binValue (t : Fin m → F) (s : ℕ) (i : Fin m) : F :=
  if s<m then topValue (knotProduct t) m s (t i) else 0

def binError (t : Fin m → F) (s : ℕ) : F :=
  if s≤m then (knotProduct t).coeff (m-s) else 0

theorem knotProduct_degree (t : Fin m → F) : (knotProduct t).natDegree=m := by
  rw [knotProduct, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  simp

theorem knotProduct_top (t : Fin m → F) : (knotProduct t).coeff m=1 := by
  have h : (knotProduct t).Monic := Polynomial.monic_prod_X_sub_C t Finset.univ
  exact (congrArg (knotProduct t).coeff (knotProduct_degree t)).symm.trans h

theorem knotProduct_root (t : Fin m → F) (i : Fin m) :
    (knotProduct t).eval (t i)=0 := by
  rw [knotProduct, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem binValue_zero (t : Fin m → F) (i : Fin m) : binValue t 0 i=1 := by
  simp [binValue,i.isLt.pos,topValue,knotProduct_top]

theorem topValue_step (H : Polynomial F) {s : ℕ} (hs : s<m) (x : F) :
    topValue H m (s+1) x = H.coeff (m-(s+1)) + x*topValue H m s x := by
  unfold topValue
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
  rw [add_comm (H.coeff (m-(s+1)))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show m-(s+1)+(j+1)=m-s+j by omega,pow_succ]
  ring

theorem topValue_end (t : Fin m → F) (i : Fin m) :
    topValue (knotProduct t) m m (t i)=0 := by
  rw [← knotProduct_root t i]
  symm
  simpa [topValue, knotProduct_degree t] using
    (Polynomial.eval_eq_sum_range (p := knotProduct t) (t i))

theorem binValue_step (t : Fin m → F) (s : ℕ) (i : Fin m) :
    t i * binValue t s i = binValue t (s+1) i - binError t (s+1) := by
  by_cases hs : s<m
  · have hh := topValue_step (knotProduct t) hs (t i)
    by_cases hn : s+1<m
    · simp only [binValue,binError,if_pos hs,if_pos hn,if_pos (by omega : s+1≤m)]
      rw [hh]
      ring
    · have he : s+1=m := by omega
      rw [he,topValue_end] at hh
      simp only [binValue,binError,if_pos hs,he,
        lt_irrefl, if_false, le_refl, if_true]
      linear_combination -hh
  · have hn : ¬s+1<m := by omega
    have hp : ¬s+1≤m := by omega
    simp [binValue,binError,hs,hn,hp]

def topCoeff (H : Polynomial F) (m j s : ℕ) : F :=
  if j≤s then H.coeff (m-s+j) else 0

def binCoeffs (t : Fin m → F) : Matrix (Fin m) (Fin m) F :=
  fun j s => topCoeff (knotProduct t) m j.val s.val

theorem binCoeffs_det (t : Fin m → F) : (binCoeffs t).det=1 := by
  classical
  have htr : (binCoeffs t).IsUpperTriangular := by
    intro i j h
    have hn : ¬i.val≤j.val := by simpa using (not_le.mpr h)
    simp [binCoeffs,topCoeff,hn]
  rw [Matrix.det_of_isUpperTriangular htr]
  have hp (j : Fin m) : m-j.val+j.val=m := by omega
  simp [binCoeffs,topCoeff,hp,knotProduct_top]

theorem binEval_matrix (t : Fin m → F) (i s : Fin m) :
    (Matrix.vandermonde t * binCoeffs t) i s = binValue t s.val i := by
  classical
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply,binCoeffs,binValue,if_pos s.isLt,
    topValue]
  rw [Fin.sum_univ_eq_sum_range (fun j => t i ^ j * topCoeff (knotProduct t) m j s.val)]
  symm
  calc
    _ = ∑ j ∈ Finset.range (s.val+1), t i ^ j * topCoeff (knotProduct t) m j s.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjs : j≤s.val := by have := Finset.mem_range.mp hj; omega
      simp [topCoeff,hjs,mul_comm]
    _ = _ := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro j _ hj
        have hjs : ¬j≤s.val := by simpa [Finset.mem_range] using hj
        simp [topCoeff,hjs]

/-- The extraction weights exist at the *actual* distinct polynomial knots.
There is no general position assumption besides distinctness of the knots. -/
theorem actual_bin_weights (t : Fin m → F) (ht : Function.Injective t)
    {a : ℕ} (ha : a<m) :
    ∃ w : Fin m → F, ∀ s, (∑ i, w i * binValue t s i) = if s=a then 1 else 0 := by
  classical
  let E := Matrix.vandermonde t * binCoeffs t
  have hE : Eᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, show E = _ from rfl,Matrix.det_mul, binCoeffs_det,mul_one]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hU : IsUnit Eᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hE)
  obtain ⟨w,hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hU)
    (fun s : Fin m => if s.val=a then 1 else 0)
  refine ⟨w, ?_⟩
  intro s
  by_cases hs : s<m
  · have hh := congrFun hw (⟨s,hs⟩ : Fin m)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, E,binEval_matrix] at hh
    simpa [mul_comm] using hh
  · have hsa : s≠a := by omega
    simp [binValue,hs,hsa]

/-- G49A's coefficient window now uses the actual interpolation system. -/
theorem actual_completed_bin_window (t : Fin m → F) (ht : Function.Injective t)
    {a : ℕ} (ha : a<m) (hapos : 0<a) :
    ∃ w : Fin m → F, (∑ i,w i)=0 ∧
      ∀ n (c : ℕ → F) (x : F), n≤a+1 →
        ∑ i, w i * completedPowerDD n (t i) x *
          (∑ s ∈ Finset.range m, c s*binValue t s i) =
          ∑ j ∈ Finset.range n, x^(n-1-j)*c (a-j) := by
  obtain ⟨w,hw⟩ := actual_bin_weights t ht ha
  have h := hw 0
  have hsum : (∑ i,w i)=0 := by
    simpa [binValue_zero,ne_of_lt hapos] using h
  exact ⟨w,hsum,fun n c x hn =>
    completed_bin_window w t (binValue t) (binValue_zero t) (binError t)
      (binValue_step t) hw ha hn c x⟩

#print axioms binValue_step
#print axioms binCoeffs_det
#print axioms actual_bin_weights
#print axioms actual_completed_bin_window
end
end RectangularH3.FirstAxes.SixOne
