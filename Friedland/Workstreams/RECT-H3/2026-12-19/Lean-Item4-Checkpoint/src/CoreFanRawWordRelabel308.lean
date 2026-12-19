import CoreFanRawWord307

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
variable {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "A" => Arm293 a b c r

def fanRawWordPerm308 (π : Equiv.Perm (Fin r)) : Equiv.Perm (A ⊕ J) :=
  Equiv.sumCongr (fanRawRowPerm299 π) (Equiv.refl _)

omit [Fintype J] in
theorem fan_raw_word_den_relabel308 (e : I ⊕ J ≃ Fiber293 a b c)
    (π : Equiv.Perm (Fin r)) (x : A ⊕ J → ℂ) :
    eval (x ∘ fanRawWordPerm308 π) (fanRawPolyDen307 e) =
      eval x (fanRawPolyDen307 e) := by
  rw [fan_raw_poly_eval_den307, fan_raw_poly_eval_den307,
    fan_raw_poly_eval_pivot307, fan_raw_poly_eval_pivot307]
  have hx : (x ∘ fanRawWordPerm308 π) ∘ Sum.inl =
      (x ∘ Sum.inl) ∘ fanRawRowPerm299 π := rfl
  rw [hx, fan_raw_poly_relabel299]
  let B := ((literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))).submatrix id (e ∘ Sum.inl)
  have h := fan_gram_cross_relabel298 (fanRawRowPerm299 π) B B
  simpa only [B, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] using congrArg Matrix.det h

theorem fan_raw_word_relabel308 (e : I ⊕ J ≃ Fiber293 a b c)
    (π : Equiv.Perm (Fin r)) (x : A ⊕ J → ℂ)
    (hD : eval x (fanRawPolyDen307 e) ≠ 0) :
    (fun i => eval (x ∘ fanRawWordPerm308 π) (fanRawWord307 e i)) =
      (fun i => eval x (fanRawWord307 e i)) := by
  have hd := fan_raw_word_den_relabel308 e π x
  have hx : (x ∘ fanRawWordPerm308 π) ∘ Sum.inl =
      (x ∘ Sum.inl) ∘ fanRawRowPerm299 π := rfl
  have hy : (x ∘ fanRawWordPerm308 π) ∘ Sum.inr = x ∘ Sum.inr := rfl
  have h₁ := fan_raw_word_split_eval307 e (x ∘ fanRawWordPerm308 π) (hd.symm ▸ hD)
  have h₂ := fan_raw_word_split_eval307 e x hD
  dsimp only at h₁ h₂
  rw [hd, hx, hy, fan_raw_gram_relabel299] at h₁
  have h := h₁.trans h₂.symm
  funext i
  simpa only [e.apply_symm_apply] using congrFun h (e.symm i)
#print axioms fan_raw_word_relabel308
end RectangularH3.FortyEight.SmallWide
