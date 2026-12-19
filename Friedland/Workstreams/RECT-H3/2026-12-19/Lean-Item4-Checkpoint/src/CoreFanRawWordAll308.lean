import CoreFanRawWord307

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

theorem fan_raw_word_all308 (e : I ⊕ J ≃ Fiber293 a b c)
    (u : A → ℂ)
    (hRank : ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hD : eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 e) ≠ 0)
    (f : Fiber293 a b c → ℂ)
    (hf : ((literalJacPoly294 a b c r).map (eval u)) *ᵥ f = 0) :
    ∃ x : A ⊕ J → ℂ, x ∘ Sum.inl = u ∧
      (fun i => eval x (fanRawWord307 e i)) = f := by
  let D := eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 e)
  let v : I → ℂ := f ∘ e ∘ Sum.inl
  let w : J → ℂ := f ∘ e ∘ Sum.inr
  let x : A ⊕ J → ℂ := Sum.elim u (D⁻¹ • w)
  have hx : x ∘ Sum.inl = u := rfl
  have hDx : eval x (fanRawPolyDen307 e) = D := by
    unfold D
    simp only [fan_raw_poly_eval_den307, fan_raw_poly_eval_pivot307, hx]; rfl
  have hG : IsUnit ((((literalJacPoly294 a b c r).map (eval u)).submatrix id (e ∘ Sum.inl))ᵀ *
      ((literalJacPoly294 a b c r).map (eval u)).submatrix id (e ∘ Sum.inl)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← hx, ← fan_raw_poly_eval_pivot307, ← fan_raw_poly_eval_den307, hDx]
    exact hD
  have hf' : ((literalJacPoly294 a b c r).map (eval u)).submatrix id e *ᵥ Sum.elim v w = 0 := by
    change ((literalJacPoly294 a b c r).map (eval u)).submatrix (Equiv.refl _) e *ᵥ Sum.elim v w = 0
    rw [Matrix.submatrix_mulVec_equiv]
    have h : Sum.elim v w ∘ e.symm = f := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j <;> simp [v,w]
    rw [h,hf]; rfl
  have hp := (fan_raw_gram_kernel299 e u hRank hG v w).mp hf'
  have hw : eval x (fanRawPolyDen307 e) • (x ∘ Sum.inr) = w := by
    rw [hDx]
    change D • D⁻¹ • w = w
    rw [smul_smul,mul_inv_cancel₀ hD,one_smul]
  have he := fan_raw_word_split_eval307 e x (hDx.symm ▸ hD)
  dsimp only at he
  rw [hw,hx,← hp] at he
  refine ⟨x,hx,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have hh := congrFun he j
  cases j <;> exact hh

#print axioms fan_raw_word_all308
end RectangularH3.FortyEight.SmallWide
