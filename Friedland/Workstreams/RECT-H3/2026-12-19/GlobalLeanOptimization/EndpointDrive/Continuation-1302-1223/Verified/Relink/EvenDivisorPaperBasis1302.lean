import EvenDivisorMarkedMoment1302
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.Block
namespace RectangularH3.EvenDivisor
open Matrix Polynomial
open scoped BigOperators

noncomputable def paperH1302 {m : ℕ} (t : Fin m→ℂ) : ℂ[X] :=
  ∏ i, (X-C (t i))

noncomputable def paperP1302 {m : ℕ} (t : Fin m→ℂ) (s : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (s+1),(paperH1302 t).coeff (m-s+j)*x^j

theorem paperH_degree1302 {m : ℕ} (t : Fin m→ℂ) :
    (paperH1302 t).natDegree=m := by
  simp [paperH1302]

theorem paperH_leading1302 {m : ℕ} (t : Fin m→ℂ) :
    (paperH1302 t).coeff m=1 := by
  have h : (paperH1302 t).Monic := monic_prod_X_sub_C t Finset.univ
  have h' : (paperH1302 t).coeff (paperH1302 t).natDegree=1 := h
  simpa only [paperH_degree1302 t] using h'

theorem paperP_zero1302 {m : ℕ} (t : Fin m→ℂ) (x : ℂ) :
    paperP1302 t 0 x=1 := by
  simp [paperP1302,paperH_leading1302]

theorem paperP_step1302 {m : ℕ} (t : Fin m→ℂ) (s : ℕ) (hs:s<m) (x : ℂ) :
    paperP1302 t (s+1) x =
      x*paperP1302 t s x + (paperH1302 t).coeff (m-(s+1)) := by
  unfold paperP1302
  rw [Finset.sum_range_succ']
  simp only [pow_zero,mul_one,add_zero,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show m-(s+1)+(j+1)=m-s+j by omega,pow_succ]
  ring

theorem paperP_last1302 {m : ℕ} (t : Fin m→ℂ) (i : Fin m) :
    paperP1302 t m (t i)=0 := by
  have he : (paperH1302 t).eval (t i)=0 := by
    simp only [paperH1302,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [Polynomial.eval_eq_sum_range,paperH_degree1302 t] at he
  simpa [paperP1302] using he

/-- Actual P_s evaluation basis on arbitrary distinct original t_i, not on
a preselected root-of-unity stencil. Needed to use the evaluation labels of
the §6.12 cyclic-polynomial matrix without changing its roots. -/
theorem paperP_surjective1302 {m : ℕ} (t : Fin m→ℂ) (ht : Function.Injective t) :
    Function.Surjective (fun v : Fin m→ℂ=>fun s : Fin m=>
      ∑ i,paperP1302 t s.val (t i)*v i) := by
  classical
  let A : Matrix (Fin m) (Fin m) ℂ := fun s j=>
    if j.val≤s.val then (paperH1302 t).coeff (m-s.val+j.val) else 0
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change (if j.val ≤ i.val then (paperH1302 t).coeff (m-i.val+j.val) else 0)=0
    have hh : i.val < j.val := hij
    exact if_neg (by omega : ¬ (j.val ≤ i.val))
  have hdiag (s : Fin m) : A s s=1 := by
    simp only [A,le_refl,if_true]
    rw [show m-s.val+s.val=m by omega,paperH_leading1302]
  have hdet : A.det=1 := by
    rw [Matrix.det_of_isLowerTriangular A htri]
    simp [hdiag]
  have hA : Function.Surjective A.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one))
  let V := (Matrix.vandermonde t).transpose
  have hd : V.det≠0 := by
    change (Matrix.vandermonde t).transpose.det≠0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hV : Function.Surjective V.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  intro z
  obtain ⟨v,hv⟩:=hA z
  obtain ⟨w,hw⟩:=hV v
  refine ⟨w,?_⟩
  have hAV : A*V=fun s i=>paperP1302 t s.val (t i) := by
    ext s i
    change (∑ j : Fin m,(if j.val≤s.val then (paperH1302 t).coeff (m-s.val+j.val) else 0)*t i^j.val)=_
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (if j ≤ s.val then (paperH1302 t).coeff (m-s.val+j) else 0)*t i^j)]
    symm
    calc
      _ = ∑ j ∈ Finset.range (s.val+1),(if j≤s.val then (paperH1302 t).coeff (m-s.val+j) else 0)*t i^j := by
        unfold paperP1302
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [if_pos (by omega : j≤s.val)]
      _ = ∑ j ∈ Finset.range m,(if j≤s.val then (paperH1302 t).coeff (m-s.val+j) else 0)*t i^j := by
        apply Finset.sum_subset (Finset.range_mono (show s.val+1≤m by omega))
        intro j hj hn
        have hn' : ¬j<s.val+1 := fun h=>hn (Finset.mem_range.mpr h)
        simp [show ¬ (j≤s.val) by omega]
  have ha : (A*V).mulVec w=z := by rw [←Matrix.mulVec_mulVec,hw,hv]
  rw [hAV] at ha
  exact ha

#print axioms paperP_surjective1302
end RectangularH3.EvenDivisor
