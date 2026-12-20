import SharedSpineActualRadicalDimension
namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

/-- At the single selected ambient point the local radical dimensions
supplied to the actual coefficient identity all have the same value. -/
theorem actual_case3a_radical_common_dimension
    {I : Type} [Fintype I] {a b c r L w κ : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (p : Fin a) (q : Fin b)
    (bU : Basis I ℂ (rawPairZeroChart p q)) (s : Fin r)
    (hdim : finrank ℂ (rawPairZeroChart p q) = L)
    (hPairDim : ∀ i, finrank ℂ (LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart p q).subtype)) = L)
    (hSupport : ∀ i, (actual_static_support_restriction N (x i) (y i) (fun j => (bU j).val)).rank = w)
    (hBorder : ∀ i, finrank ℂ (LinearMap.range
      (literalRadicalBorder (x i) (y i) (z i) N (rawPairZeroChart p q))) = κ) :
    ∃ m : ℕ, ∀ i, finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N)
        (rawPairZeroChart p q)).map
        (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
          (rawPairZeroChart p q).subtype)) = m := by
  have hm := actual_radical_finrank_from_literal_border (x s) (y s) (z s) N
    (rawPairZeroChart p q) bU
  rw [hBorder s,hdim,hSupport s] at hm
  refine ⟨finrank ℂ (actualRawJ (x s) (y s) (z s) (rawNormal N) (rawPairZeroChart p q)),?_⟩
  intro i
  refine actual_radical_image_dimension_at_border x y z N p q bU i hdim
    (hPairDim i) (hSupport i) ?_
  rw [hBorder i]
  exact hm

#print axioms actual_case3a_radical_common_dimension
end RectangularH3.SharedSpine.Literal
