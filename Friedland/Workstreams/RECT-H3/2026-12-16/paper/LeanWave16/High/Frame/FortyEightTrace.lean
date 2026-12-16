import FortyEightProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Support trace from a genuine projector with constant diagonal.
There is no full-spark assumption at this stage. -/
namespace RectangularH3.FortyEight
open Matrix Module
open scoped Matrix
variable {I : Type*} [Fintype I]

theorem projected_diag_nonneg (R : Matrix I I ℂ) (h : Rᴴ * R = R) (i : I) :
    0 ≤ (R i i).re := by
  have he : (R i i).re = ((Rᴴ * R) i i).re := by rw [h]
  rw [he, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  rw [Matrix.conjTranspose_apply, re_star_mul_self]
  exact Complex.normSq_nonneg _

theorem projected_diag_mono {P Q : Matrix I I ℂ}
    (hp : Pᴴ = P) (hpi : P * P = P)
    (hq : Qᴴ = Q) (hqi : Q * Q = Q)
    (h : ∀ i, P *ᵥ Q.col i = Q.col i) (i : I) : (Q i i).re ≤ (P i i).re := by
  have h₁ : P * Q = Q := by
    ext j k
    exact congrFun (h k) j
  have h₂ : Q * P = Q := by
    have hx := congrArg Matrix.conjTranspose h₁
    rwa [Matrix.conjTranspose_mul, hp, hq] at hx
  have he : (P-Q)ᴴ * (P-Q) = P-Q := by
    rw [Matrix.conjTranspose_sub,hp,hq,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_sub,hpi,h₁,h₂,hqi,sub_self,sub_zero]
  have hn := projected_diag_nonneg _ he i
  rw [Matrix.sub_apply, Complex.sub_re] at hn
  exact sub_nonneg.mp hn

/-- The balanced-frame hypothesis expressed on the ambient coordinates. -/
def BalancedProjection (code : Submodule ℂ (I → ℂ)) : Prop :=
  ∃ P : Matrix I I ℂ, Pᴴ = P ∧ P * P = P ∧
    (∀ w ∈ code, P *ᵥ w = w) ∧
    ∀ i, (P i i).re = (finrank ℂ code : ℝ) / Fintype.card I

theorem trace_on_support {code W : Submodule ℂ (I → ℂ)}
    (h : BalancedProjection code) (hw : W ≤ code)
    (s : Finset I) (hs : ∀ w ∈ W, ∀ i ∉ s, w i = 0) :
    (finrank ℂ W : ℝ) ≤ s.card * ((finrank ℂ code : ℝ) / Fintype.card I) := by
  classical
  obtain ⟨P,hp,hpi,hcode,hdiag⟩ := h
  obtain ⟨Q,hq,hqi,ht,hcol⟩ := subcode_projection W
  have hle := projected_diag_mono hp hpi hq hqi (fun i => hcode _ (hw (hcol i)))
  calc
    _ = Q.trace.re := by rw [ht, Complex.natCast_re]
    _ = ∑ i, (Q i i).re := Complex.re_sum _ _
    _ = ∑ i ∈ s, (Q i i).re := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have he : Q i i = 0 := hs _ (hcol i) i hi
      rw [he,Complex.zero_re]
    _ ≤ ∑ i ∈ s, (P i i).re := Finset.sum_le_sum fun i _ => hle i
    _ = _ := by simp [hdiag]

theorem balanced_support_bound {code W : Submodule ℂ (I → ℂ)}
    (h : BalancedProjection code) (hw : W ≤ code)
    (hn : 0 < Fintype.card I) (hc : 0 < (finrank ℂ code : ℝ))
    (s : Finset I) (hs : ∀ w ∈ W, ∀ i ∉ s, w i = 0) :
    Fintype.card I * ((finrank ℂ W : ℝ) / finrank ℂ code) ≤ s.card := by
  have hn' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast hn
  have hle := trace_on_support h hw s hs
  rw [← mul_div_assoc] at hle ⊢
  rw [div_le_iff₀ hc, mul_comm (Fintype.card I : ℝ)]
  exact (le_div_iff₀ hn').mp hle

#print axioms projected_diag_nonneg
#print axioms projected_diag_mono
#print axioms trace_on_support
#print axioms balanced_support_bound
end RectangularH3.FortyEight
