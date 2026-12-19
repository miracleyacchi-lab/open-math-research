import CoreFanRadialIntersection314
import CoreFanRawWord307
import CoreFanFullStationaryAssembly362

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

theorem good_gram_basic510 {a b c r : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (e : I ⊕ J ≃ Fiber293 a b c)
    (hR : ∀ u : Arm293 a b c r → ℂ, ((literalJacPoly294 a b c r).map (eval u)).rank≤Fintype.card I)
    (x : Arm293 a b c r ⊕ J → ℂ) (hD : eval x (fanRawPolyDen307 e)≠0) :
    let m := literalMarkOf294 (x ∘ Sum.inl)
    (∀ n : Mark293 a b c r, (literalJac293 n).rank ≤ (literalJac293 m).rank) ∧
      literalJac293 m *ᵥ (fun p => eval x (fanRawWord307 e p))=0 := by
  dsimp only
  let H := (literalJacPoly294 a b c r).map (eval (x ∘ Sum.inl))
  let B := H.submatrix _root_.id (e ∘ Sum.inl)
  have hG : IsUnit (Bᵀ*B).det := by
    rw [fan_raw_poly_eval_den307,fan_raw_poly_eval_pivot307] at hD
    exact isUnit_iff_ne_zero.mpr hD
  have hB : B.rank = Fintype.card I := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj (f := B.mulVecLin)
      (fan_gram_mulVec_injective298 B hG),Module.finrank_pi]
  have hle : B.rank ≤ H.rank := Matrix.rank_submatrix_le _ _ _
  have hk := fan_raw_word_literal_kernel307 e x (hR _) hD
  rw [eval_literalJac294] at hk
  refine ⟨?_,hk⟩
  intro n
  have hn := hR (literalMarkPack294 n)
  rw [eval_literalJac294,literalMarkOf_pack294] at hn
  rw [hB] at hle
  rw [show H = literalJac293 (literalMarkOf294 (x ∘ Sum.inl)) from eval_literalJac294 _] at hle
  exact hn.trans hle

#print axioms good_gram_basic510
end
end RectangularH3.FortyEight.SmallWide
