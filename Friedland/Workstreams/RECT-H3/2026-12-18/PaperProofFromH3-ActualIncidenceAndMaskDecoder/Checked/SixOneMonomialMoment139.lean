import SixOneBinExact132
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin

/-! Actual monomial extraction for the odd SIX_ONE normalized source.
The degree gate below prevents moment wraparound, so no polynomial-part
basis or free derivative rows are needed. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {F : Type*} [Field F] {p : ℕ}

/-- Solve the exact transposed Vandermonde moment conditions at the same
distinct nodes that occur in the position-dependent completed differences. -/
theorem monomial_moment_weights (t : Fin p → F) (ht : Function.Injective t)
    {A : ℕ} (_hA : A<p) :
    ∃ w : Fin p → F, ∀ n, n<p → (∑ i,w i*t i^n)=if n=A then 1 else 0 := by
  classical
  let V := (Matrix.vandermonde t)ᵀ
  have hV : V.det≠0 := by
    change (Matrix.vandermonde t)ᵀ.det≠0
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  obtain ⟨w,hw⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hV.isUnit))
    (fun i : Fin p => if i.val=A then 1 else 0)
  refine ⟨w,fun n hn => ?_⟩
  have h := congrFun hw (⟨n,hn⟩ : Fin p)
  simpa only [V,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply,
    mul_comm] using h

theorem dd_monomial_sum (w t : Fin p → F) (A n e : ℕ) (x : F)
    (hw : ∀ k, k<p → (∑ i,w i*t i^k)=if k=A then 1 else 0)
    (hp : ∀ r, r<n → e+r<p) :
    ∑ i,w i*completedPowerDD n (t i) x*t i^e =
      ∑ r ∈ Finset.range n,x^(n-1-r)*(if e+r=A then 1 else 0) := by
  classical
  have row (i : Fin p) :
      w i*completedPowerDD n (t i) x*t i^e =
        ∑ r ∈ Finset.range n,x^(n-1-r)*(w i*t i^(e+r)) := by
    unfold completedPowerDD
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_add]
    ring
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.mul_sum,hw (e+r) (hp r (Finset.mem_range.mp hr))]

/-- A marked exponent below the shifted block gives zero; the owning
exponent in the shifted block recovers precisely its unshifted power. -/
theorem dd_monomial_block (w t : Fin p → F) (w₀ w₁ : ℕ) (x : F)
    (hw : ∀ k, k<p → (∑ i,w i*t i^k)=if k=w₀+w₁-1 then 1 else 0)
    (hp : w₀+2*w₁-2<p) :
    (∀ s < w₀, (∑ i,w i*completedPowerDD w₁ (t i) x*t i^s)=0) ∧
    (∀ s < w₁, (∑ i,w i*completedPowerDD w₁ (t i) x*t i^(w₀+s))=x^s) := by
  constructor
  · intro s hs
    rw [dd_monomial_sum w t (w₀+w₁-1) w₁ s x hw (by omega)]
    apply Finset.sum_eq_zero
    intro r hr
    have hl := Finset.mem_range.mp hr
    rw [if_neg (by omega),mul_zero]
  · classical
    intro s hs
    rw [dd_monomial_sum w t (w₀+w₁-1) w₁ (w₀+s) x hw (by omega)]
    have hiff (r : ℕ) : w₀+s+r=w₀+w₁-1 ↔ r=w₁-1-s := by omega
    simp_rw [hiff,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (by omega))]
    rw [show w₁-1-(w₁-1-s)=s by omega]

def monomialBin {w : ℕ} (offset : ℕ) (a : Fin w → F) (x : F) : F :=
  ∑ s,a s*x^(offset+s.val)

theorem normalized_monomial_realization (t : Fin p → F) (ht : Function.Injective t)
    {w₀ w₁ : ℕ} (h₀ : 0<w₀) (h₁ : 0<w₁) (ha : 0<w₀+w₁-1)
    (hp : w₀+2*w₁-2<p) :
    ∃ w : Fin p → F, (∑ i,w i)=0 ∧ w≠0 ∧
      ∀ (a : Fin w₀ → F) (b : Fin w₁ → F) (η x : F),
        (∑ i, w i*completedPowerDD w₁ (t i) x *
          (monomialBin 0 a (t i)+η*monomialBin w₀ b (t i))) =
          η * monomialBin 0 b x := by
  classical
  have hmark : w₀+w₁-1<p := by omega
  obtain ⟨w,hw⟩ := monomial_moment_weights t ht hmark
  have hsum : (∑ i,w i)=0 := by
    simpa [ne_of_lt ha] using hw 0 (by omega)
  have hne : w≠0 := by
    intro hz
    have hh := hw (w₀+w₁-1) hmark
    simp [hz] at hh
  refine ⟨w,hsum,hne,?_⟩
  intro a b η x
  obtain ⟨hleft,hright⟩ := dd_monomial_block w t w₀ w₁ x hw hp
  have move {n : ℕ} (s : ℕ) (c : Fin n → F) :
      ∑ i,w i*completedPowerDD w₁ (t i) x*monomialBin s c (t i) =
      ∑ j,c j*(∑ i,w i*completedPowerDD w₁ (t i) x*t i^(s+j.val)) := by
    unfold monomialBin
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have expand (i : Fin p) :
      w i*completedPowerDD w₁ (t i) x*(monomialBin 0 a (t i)+η*monomialBin w₀ b (t i)) =
        w i*completedPowerDD w₁ (t i) x*monomialBin 0 a (t i) +
          η*(w i*completedPowerDD w₁ (t i) x*monomialBin w₀ b (t i)) := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,move,move]
  have hl (j : Fin w₀) :
      (∑ i,w i*completedPowerDD w₁ (t i) x*t i^j.val)=0 :=
    hleft j.val j.isLt
  have hr (j : Fin w₁) :
      (∑ i,w i*completedPowerDD w₁ (t i) x*t i^(w₀+j.val))=x^j.val :=
    hright j.val j.isLt
  simp [hl,hr,monomialBin]

#print axioms monomial_moment_weights
#print axioms dd_monomial_block
#print axioms normalized_monomial_realization
end
end RectangularH3.FirstAxes.SixOne
