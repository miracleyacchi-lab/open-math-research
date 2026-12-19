import CoreFanRawGram299
import Mathlib.Algebra.MvPolynomial.Rename

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
noncomputable section

variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r
local notation "P" => MvPolynomial (A ⊕ J) ℂ

def fanRawPolyPivot307 (e : I ⊕ J ≃ Fiber293 a b c) : Matrix A I P :=
  ((literalJacPoly294 a b c r).submatrix id (e ∘ Sum.inl)).map (rename Sum.inl)

def fanRawPolyFree307 (e : I ⊕ J ≃ Fiber293 a b c) : Matrix A J P :=
  ((literalJacPoly294 a b c r).submatrix id (e ∘ Sum.inr)).map (rename Sum.inl)

omit [Fintype J] in
def fanRawPolyDen307 (e : I ⊕ J ≃ Fiber293 a b c) : P :=
  let B := fanRawPolyPivot307 (r := r) e
  (Bᵀ * B).det

def fanRawWord307 (e : I ⊕ J ≃ Fiber293 a b c) : Fiber293 a b c → P :=
  let B := fanRawPolyPivot307 (r := r) e
  let C := fanRawPolyFree307 (r := r) e
  let F : J → P := fun j => X (.inr j)
  (Sum.elim ((-(Bᵀ * B).adjugate * (Bᵀ * C)) *ᵥ F)
    (fun j => fanRawPolyDen307 e * F j)) ∘ e.symm

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem fan_raw_poly_eval_pivot307 (e : I ⊕ J ≃ Fiber293 a b c) (x : A ⊕ J → ℂ) :
    (fanRawPolyPivot307 e).map (eval x) =
      ((literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))).submatrix id (e ∘ Sum.inl) := by
  ext i j
  simp [fanRawPolyPivot307, eval_rename]

omit [Fintype J] [Fintype I] [DecidableEq I] in
theorem fan_raw_poly_eval_free307 (e : I ⊕ J ≃ Fiber293 a b c) (x : A ⊕ J → ℂ) :
    (fanRawPolyFree307 e).map (eval x) =
      ((literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))).submatrix id (e ∘ Sum.inr) := by
  ext i j
  simp [fanRawPolyFree307, eval_rename]

omit [Fintype J] in
theorem fan_raw_poly_eval_den307 (e : I ⊕ J ≃ Fiber293 a b c) (x : A ⊕ J → ℂ) :
    eval x (fanRawPolyDen307 e) =
      (((fanRawPolyPivot307 e).map (eval x))ᵀ * (fanRawPolyPivot307 e).map (eval x)).det := by
  rw [fanRawPolyDen307, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
    Matrix.transpose_map]

omit [Fintype J] in
theorem fan_raw_word_den_open307 (e : I ⊕ J ≃ Fiber293 a b c)
    (seed : ∃ u : A → ℂ, Function.Injective
      (((literalJacPoly294 a b c r).map (eval u)).submatrix id (e ∘ Sum.inl)).mulVec) :
    RectangularH3.Contact.Generic (fun x : A ⊕ J → ℂ => eval x (fanRawPolyDen307 e) ≠ 0) := by
  obtain ⟨u,hu⟩ := (fan_raw_gram_open299 e seed).nonempty
  let x : A ⊕ J → ℂ := Sum.elim u (fun _ => 0)
  have hx : eval x (fanRawPolyDen307 e) ≠ 0 := by
    rw [fan_raw_poly_eval_den307, fan_raw_poly_eval_pivot307]
    exact hu.ne_zero
  exact ⟨fanRawPolyDen307 e, fun h => hx (by rw [h,map_zero]), fun _ h => h⟩

theorem fan_raw_word_split_eval307 (e : I ⊕ J ≃ Fiber293 a b c) (x : A ⊕ J → ℂ)
    (hDen : eval x (fanRawPolyDen307 e) ≠ 0) :
    let w := eval x (fanRawPolyDen307 e) • (x ∘ Sum.inr)
    (fun j => eval x (fanRawWord307 e (e j))) =
      Sum.elim (fanRawGram299 e (x ∘ Sum.inl) *ᵥ w) w := by
  let B := fanRawPolyPivot307 (r := r) e
  let C := fanRawPolyFree307 (r := r) e
  let Bx := B.map (eval x)
  let Cx := C.map (eval x)
  let H := (literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))
  let F : J → P := fun j => X (.inr j)
  let D := eval x (fanRawPolyDen307 e)
  let w : J → ℂ := fun j => x (.inr j)
  have hD : D = (Bxᵀ * Bx).det := fan_raw_poly_eval_den307 e x
  have hG : IsUnit (Bxᵀ * Bx).det := isUnit_iff_ne_zero.mpr (hD ▸ hDen)
  have heB : Bx = H.submatrix id (e ∘ Sum.inl) := fan_raw_poly_eval_pivot307 e x
  have heC : Cx = H.submatrix id (e ∘ Sum.inr) := fan_raw_poly_eval_free307 e x
  have hN : ((-(Bᵀ * B).adjugate) * (Bᵀ * C)).map (eval x) =
      D • fanGramPivot298 Bx Cx := by
    have hn : (-(Bᵀ * B).adjugate).map (eval x) =
        -((Bᵀ * B).adjugate.map (eval x)) := by ext i j; simp
    rw [Matrix.map_mul, hn, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    change (-(Bxᵀ * Bx).adjugate) * (Bxᵀ * Cx) = _
    rw [fanGramPivot298, Matrix.inv_def, Ring.inverse_eq_inv, ← smul_neg, Matrix.smul_mul,
      smul_smul, hD, mul_inv_cancel₀ hG.ne_zero, one_smul]
  change (fun j => eval x (fanRawWord307 e (e j))) =
      Sum.elim (fanRawGram299 e (x ∘ Sum.inl) *ᵥ (D • w)) (D • w)
  funext j
  cases j with
  | inl i =>
      unfold fanRawWord307
      change eval x ((Sum.elim _ _ (e.symm (e (.inl i))))) = _
      rw [e.symm_apply_apply]
      change eval x (((-(Bᵀ * B).adjugate * (Bᵀ * C)) *ᵥ F) i) = _
      rw [RingHom.map_mulVec, hN, Matrix.smul_mulVec, Matrix.mulVec_smul]
      rw [show (eval x ∘ F) = w from funext (fun _ => eval_X _)]
      rw [heB,heC]
      rfl
  | inr i => simp [fanRawWord307, D, w]

theorem fan_raw_word_literal_kernel307 (e : I ⊕ J ≃ Fiber293 a b c) (x : A ⊕ J → ℂ)
    (hRank : ((literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))).rank ≤ Fintype.card I)
    (hDen : eval x (fanRawPolyDen307 e) ≠ 0) :
    ((literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))) *ᵥ
      (fun i => eval x (fanRawWord307 e i)) = 0 := by
  let H := (literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))
  let D := eval x (fanRawPolyDen307 e)
  let w : J → ℂ := fun j => x (.inr j)
  have hG : IsUnit (((H.submatrix id (e ∘ Sum.inl))ᵀ * H.submatrix id (e ∘ Sum.inl)).det) := by
    apply isUnit_iff_ne_zero.mpr
    rw [← fan_raw_poly_eval_pivot307 e x, ← fan_raw_poly_eval_den307 e x]
    exact hDen
  have hW : (fun j => eval x (fanRawWord307 e (e j))) =
      Sum.elim (fanRawGram299 e (x ∘ Sum.inl) *ᵥ (D • w)) (D • w) :=
    fan_raw_word_split_eval307 e x hDen
  have h := (fan_raw_gram_kernel299 e (x ∘ Sum.inl) hRank hG
      (fanRawGram299 e (x ∘ Sum.inl) *ᵥ (D • w)) (D • w)).mpr rfl
  rw [← hW] at h
  change H.submatrix (Equiv.refl _) e *ᵥ (fun j => eval x (fanRawWord307 e (e j))) = 0 at h
  rw [Matrix.submatrix_mulVec_equiv] at h
  change H *ᵥ (fun i => eval x (fanRawWord307 e i)) = 0
  have hr : ((fun j => eval x (fanRawWord307 e (e j))) ∘ e.symm) =
      (fun i => eval x (fanRawWord307 e i)) := by funext j; simp
  rw [hr] at h
  exact h

#print axioms fan_raw_word_literal_kernel307
end
end RectangularH3.FortyEight.SmallWide
