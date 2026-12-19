import CoreFanActualContactQuotient370
import CoreFanDefectSlice315

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- The saturation guard is evaluated at the original Gram coordinates,
not at a second sample with merely the same maximal rank. -/
theorem actual_contact_gram_quotient370 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (s ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let m := literalMarkOf294 u
      let T := slices293 (fun i => eval x (fanRawWord307 s i))
      let R := rawRadialSpan313 u
      let K := ker T.transpose.mulVecLin
      let S := (extendedContact308 Sum.inl (fanRawWord307 s) x).map R.mkQ
      let U := fun i : Fin r => (rawPairTangent313 u i).map R.mkQ
      (∀ i, 2 ≤ finrank ℂ (ker (fixedPairMatrix364 m i * T).mulVecLin)) →
        S = (⨆ i, K.map R.mkQ ⊓ U i) ∧ ∀ i, S ⊓ U i = K.map R.mkQ ⊓ U i) := by
  obtain ⟨g,hg,hSat⟩ := literal_full_support_saturation368 (r:=r) s
  have hgOpen : Generic (fun x => ∀ i, eval x (g i) ≠ 0) :=
    generic_forall (fun i => ⟨g i,hg i,fun _ hx => hx⟩)
  refine (((fan_defect_slice_max_open315 h s hR hSeed).and
    (fan_raw_word_den_open307 s hSeed)).and hgOpen).mono ?_
  intro x ⟨⟨⟨hf,hMax,_⟩,hD⟩,hG⟩
  dsimp only
  intro hs
  let u := x ∘ Sum.inl
  let m := literalMarkOf294 u
  let T := slices293 (fun i => eval x (fanRawWord307 s i))
  have hU : literalMarkPack294 m = u := by
    funext ⟨i,k⟩
    rcases k with k | (k|k) <;> rfl
  have hd : eval (Sum.elim u (fun _ : J => 0)) (fanRawPolyDen307 s) =
      eval x (fanRawPolyDen307 s) := by
    simp only [fan_raw_poly_eval_den307, fan_raw_poly_eval_pivot307, u]
    rfl
  have hx : Sum.elim u (fun j : J => (eval x (fanRawPolyDen307 s))⁻¹ *
        T (s (.inr j)).1 (s (.inr j)).2) = x := by
    funext j
    cases j with
    | inl k => rfl
    | inr k =>
      have he := congrFun (fan_raw_word_split_eval307 s x hD) (.inr k)
      change eval x (fanRawWord307 s (s (.inr k))) = eval x (fanRawPolyDen307 s) * x (.inr k) at he
      change (eval x (fanRawPolyDen307 s))⁻¹ *
        eval x (fanRawWord307 s (s (.inr k))) = x (.inr k)
      rw [he,← mul_assoc,inv_mul_cancel₀ hD,one_mul]
  rw [eval_literalJac294] at hf
  have hb := hSat m T hR hMax hf hs
  dsimp only at hb
  rw [hU,hd,hx] at hb
  exact actual_contact_radial_quotient370 Sum.inl (fanRawWord307 s) x hf (hb hD hG)

#print axioms actual_contact_gram_quotient370
end
end RectangularH3.FortyEight.SmallWide
