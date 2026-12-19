import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic

/-!
# Shared parameters, not independent specializations

A certificate for a principal open is a nonzero polynomial forcing a condition
wherever it does not vanish.  The parameters are shared; a test may have its
own output and input types and need not have the same witness as another.
-/

namespace RectangularH3.Contact

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- A sufficient principal open on affine parameter space. -/
def Generic (P : (σ → K) → Prop) : Prop :=
  ∃ f : MvPolynomial σ K, f ≠ 0 ∧ ∀ x : σ → K, eval x f ≠ 0 → P x

theorem Generic.mono {P Q : (σ → K) → Prop} (h : Generic P) (f : ∀ x, P x → Q x) :
    Generic Q := by
  obtain ⟨p, hp, hw⟩ := h
  exact ⟨p, hp, fun x hx => f x (hw x hx)⟩

theorem Generic.and {P Q : (σ → K) → Prop} (h : Generic P) (g : Generic Q) :
    Generic (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨q, hq, hz⟩ := g
  refine ⟨p*q, mul_ne_zero hp hq, ?_⟩
  intro x hx
  rw [map_mul] at hx
  exact ⟨hw x (left_ne_zero_of_mul hx), hz x (right_ne_zero_of_mul hx)⟩

theorem Generic.nonempty [Infinite K] {P : (σ → K) → Prop} (h : Generic P) :
    ∃ x, P x := by
  obtain ⟨p,hp,hg⟩ := h
  by_contra hn
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra hne
  exact hn ⟨x,hg x hne⟩

theorem generic_forall {T : Type*} [Fintype T] {P : T → (σ → K) → Prop}
    (h : ∀ t, Generic (P t)) :
    Generic (fun x => ∀ t, P t x) := by
  classical
  unfold Generic at h
  choose f hf hw using h
  refine ⟨∏ t, f t, Finset.prod_ne_zero_iff.mpr (fun t _ => hf t), ?_⟩
  intro x hx t
  rw [map_prod] at hx
  exact hw t x (Finset.prod_ne_zero_iff.mp hx t (Finset.mem_univ _))

/-- A single full-row-rank witness produces a sufficient principal open.
The determinant is never calculated: a fixed right inverse at the witness
gives a square test on this one block. -/
theorem generic_surjective {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial σ K))
    (h : ∃ x : σ → K, Function.Surjective (M.map (eval x)).mulVec) :
    Generic (fun x : σ → K => Function.Surjective (M.map (eval x)).mulVec) := by
  classical
  obtain ⟨x₀,h₀⟩ := h
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : K →+* MvPolynomial σ K)
  have hs (x : σ → K) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : K →+* MvPolynomial σ K)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show L = _ from rfl, Matrix.map_mul, hb]
  have h₁ : eval x₀ L.det = 1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det ≠ 0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  refine ⟨L.det,hn,?_⟩
  intro x hx
  rw [hs] at hx
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u, (Matrix.mulVec_mulVec _ _ _).trans hu⟩

/-- Full-rank certificates for finitely many varying-size blocks on a
common parameter space can be witnessed at a single parameter list. -/
theorem simultaneous_surjective {σ T : Type*} [Fintype T] {I J : T → Type*}
    [∀ t, Fintype (I t)] [∀ t, Fintype (J t)]
    (M : ∀ t, Matrix (I t) (J t) (MvPolynomial σ ℂ))
    (h : ∀ t, ∃ x : σ → ℂ, Function.Surjective ((M t).map (eval x)).mulVec) :
    ∃ x : σ → ℂ, ∀ t, Function.Surjective ((M t).map (eval x)).mulVec := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  exact (generic_forall (fun t => generic_surjective (M t) (h t))).nonempty

#print axioms simultaneous_surjective

end RectangularH3.Contact
