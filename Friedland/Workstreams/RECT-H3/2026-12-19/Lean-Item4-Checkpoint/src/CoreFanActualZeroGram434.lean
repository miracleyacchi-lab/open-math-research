import CoreFanActualQuotientPositive433
import CoreFanRadialIntersection314

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact

/-- At a full-support mark of nullity at most one on the original generic
Gram configuration, the true contact intersection vanishes, while both
the width and restricted outer flag remain nonzero. -/
theorem actual_zero_gram_widths434 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (s ∘ Sum.inl)).mulVec)
    (x₀ x₁ : Fin a) (y₀ : Fin b) (hn : x₁ ≠ x₀)
    (hsize : r-1 ≤ (a-1)*(b-1)) (hc : L a b < c) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl (fanRawWord307 s) x
      let G := slices293 (fun j => eval x (fanRawWord307 s j))
      let Z := S.dualAnnihilator
      let P := range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin)
      P ≤ Z ∧ ∀ i, G.rank = c →
      finrank ℂ (ker (fixedPairMatrix364 (literalMarkOf294 u) i * G).mulVecLin) ≤ 1 →
      let T := rawPairTangent313 u i
      let w := finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype))
      let g := finrank ℂ ↥(Z ⊓ (R ⊔ T).dualAnnihilator)
      S.map R.mkQ ⊓ T.map R.mkQ = ⊥ ∧ 0 < w ∧ 0 < g) := by
  let e : Arm293 a b c r ↪ Arm293 a b c r ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  refine (((fan_defect_slice_max_open315 h s hR hSeed).and
    (fan_nonzero_pair_open313 e x₀ y₀)).and
    (fan_all_radial_intersections_open314 (Nat.zero_lt_of_lt x₀.isLt)
      (Nat.zero_lt_of_lt y₀.isLt) hsize e)).mono ?_
  intro x ⟨⟨⟨hf,_,_⟩,hm⟩,hRad⟩
  dsimp only
  rw [eval_literalJac294] at hf
  refine ⟨(actual_flag_support_comparison370 Sum.inl (fanRawWord307 s) x hf).1, ?_⟩
  intro i hp hnul
  have h0 := actual_contact_intersection_zero370 Sum.inl (fanRawWord307 s) x hf i x₀ y₀
    (hm i).1 (hm i).2 hc hnul
  have hpos := actual_quotient_tangent_positive433 (x ∘ Sum.inl) i x₀ x₁ y₀ hn
    (hm i).1 (hm i).2 (hRad i)
  obtain ⟨_,hw,hg⟩ := actual_zero_contact_widths432 Sum.inl (fanRawWord307 s) x i x₀ y₀
    (hm i).1 (hm i).2 hf hc
  exact ⟨h0,((hw h0).2).mpr hpos,hg hp⟩

#print axioms actual_zero_gram_widths434
end RectangularH3.FortyEight.SmallWide
