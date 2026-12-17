import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Union


/-! Finite complex orthogonal projections without an analytic norm API.
The matrix is constructed for each subcode, even a zero subcode. -/
namespace RectangularH3.FortyEight
open Matrix Module
open scoped Matrix
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem vec_zero_of_sq_zero (v : I → ℂ) (h : star v ⬝ᵥ v = 0) : v = 0 := by
  have hh : ∑ i, Complex.normSq (v i) = 0 := by
    have he := congrArg Complex.re h
    unfold dotProduct at he
    rw [Complex.re_sum, Complex.zero_re] at he
    exact (Finset.sum_congr rfl (fun i _ => (re_star_mul_self (v i)).symm)).trans he
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (v j))).mp hh i (Finset.mem_univ i))

theorem gram_unit [DecidableEq J] (A : Matrix I J ℂ) (h : LinearIndependent ℂ A.col) :
    IsUnit (Aᴴ * A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v he
  apply (Matrix.mulVec_injective_iff.mpr h)
  have e : (Aᴴ * A) *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,he,sub_self]
  have z : A *ᵥ (u-v) = 0 := by
    apply vec_zero_of_sq_zero
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, e, dotProduct_zero]
  rw [Matrix.mulVec_sub, sub_eq_zero] at z
  exact z

/-- A Hermitian idempotent of trace dim W with every column in W.
In particular the matrix vanishes off the support in its row index. -/
theorem subcode_projection (W : Submodule ℂ (I → ℂ)) :
    ∃ Q : Matrix I I ℂ, Qᴴ = Q ∧ Q * Q = Q ∧
      Q.trace = finrank ℂ W ∧ ∀ i, Q.col i ∈ W := by
  classical
  let J := Fin (finrank ℂ W)
  let v := Module.finBasis ℂ W
  let A : Matrix I J ℂ := Matrix.of fun i j => (v j).val i
  have hi : LinearIndependent ℂ A.col := v.linearIndependent.map' W.subtype W.ker_subtype
  let G := Aᴴ * A
  let Q := A * G⁻¹ * Aᴴ
  have hu : IsUnit G.det := gram_unit A hi
  have he : Q * A = A := by
    unfold Q
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    change A * (G⁻¹ * G) = A
    rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · have hg : Gᴴ = G := by simp [G]
    unfold Q
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, hg,
      Matrix.mul_assoc]
  · calc Q * Q = Q * (A * G⁻¹ * Aᴴ) := rfl
         _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  · unfold Q
    rw [Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hu, Matrix.trace_one,
      Fintype.card_fin]
  · intro i
    have hspan : Submodule.span ℂ (Set.range A.col) ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (v j).property
    apply hspan
    rw [← Matrix.range_mulVecLin]
    refine ⟨(G⁻¹ * Aᴴ).col i, ?_⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Matrix.mulVec_single_one]

#print axioms vec_zero_of_sq_zero
#print axioms gram_unit
#print axioms subcode_projection
end
end RectangularH3.FortyEight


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


/-! Balanced frame equations imply the projector assumptions. Normalization
uses (ρ/N) Aᴴ A = 1; no spectral theorem or full-spark limit is needed. -/
namespace RectangularH3.FortyEight
open Matrix Module
open scoped Matrix
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

def UnitTight (A : Matrix I J ℂ) : Prop :=
  (((Fintype.card J : ℝ) / Fintype.card I : ℝ) : ℂ) • (Aᴴ * A) = 1 ∧
  ∀ i, (A * Aᴴ) i i = 1

theorem tight_frame_projection (A : Matrix I J ℂ) (h : UnitTight A) :
    finrank ℂ (LinearMap.range A.mulVecLin) = Fintype.card J ∧
    BalancedProjection (LinearMap.range A.mulVecLin) := by
  let w : ℝ := (Fintype.card J : ℝ) / Fintype.card I
  let L := (w:ℂ) • Aᴴ
  have hL : L * A = 1 := by unfold L; rw [Matrix.smul_mul]; exact h.1
  have hi : Function.Injective A.mulVecLin := by
    intro u v huv
    change A *ᵥ u = A *ᵥ v at huv
    have he := congrArg (fun x => L *ᵥ x) huv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL,
      Matrix.one_mulVec, Matrix.one_mulVec] at he
  have hr : finrank ℂ (LinearMap.range A.mulVecLin) = Fintype.card J := by
    rw [LinearMap.finrank_range_of_inj hi, finrank_pi]
  refine ⟨hr,A * L,?_,?_,?_,?_⟩
  · unfold L
    rw [Matrix.mul_smul,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc A L A, hL,Matrix.mul_one]
  · rintro _ ⟨u,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hL,Matrix.mul_one]
  · intro i
    unfold L
    rw [Matrix.mul_smul, Matrix.smul_apply, h.2, smul_eq_mul, mul_one,
      Complex.ofReal_re, hr]

#print axioms tight_frame_projection
end RectangularH3.FortyEight


namespace RectangularH3.FortyEight
open Module Matrix
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Select one actual codeword simultaneously carrying every supported
coordinate of a subcode, including the zero-subcode case. -/
theorem exists_balanced_word134 (A : Matrix I J ℂ) (h : UnitTight A)
    (hI : 0 < Fintype.card I) (hJ : 0 < Fintype.card J)
    (W : Submodule ℂ (I → ℂ)) (hw : W ≤ LinearMap.range A.mulVecLin) :
    ∃ (w : I → ℂ) (S : Finset I),
      w ∈ W ∧ (∀ i, i ∈ S ↔ w i ≠ 0) ∧
      ((Fintype.card I : ℝ) * (finrank ℂ W / (Fintype.card J : ℝ))) ≤ S.card := by
  classical
  let S := Finset.univ.filter (fun i : I => ∃ w ∈ W, w i ≠ 0)
  have hz (w : I → ℂ) (hw : w ∈ W) (i : I) (hi : i ∉ S) : w i = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,hne⟩)
  have hnon (i : S) : ∃ w ∈ W, (LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i.val) w ≠ 0 :=
    (Finset.mem_filter.mp i.property).2
  obtain ⟨w,hw',hgood⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    W (fun i : S => LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i.val) hnon
  have hS (i : I) : i ∈ S ↔ w i ≠ 0 := by
    constructor
    · intro hi
      exact hgood ⟨i,hi⟩
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw',hi⟩
  obtain ⟨hr,ht⟩ := tight_frame_projection A h
  have hc : 0 < (finrank ℂ (LinearMap.range A.mulVecLin) : ℝ) := by
    rw [hr]
    exact_mod_cast hJ
  refine ⟨w,S,hw',hS,?_⟩
  have hh := balanced_support_bound ht hw hI hc S hz
  simpa only [hr] using hh

#print axioms exists_balanced_word134
end
end RectangularH3.FortyEight
