import SharedSpineActualRadicalBorder
import SharedSpineActualAllPairRankGuard
namespace RectangularH3.SharedSpine.Literal
open Module LinearMap Matrix MvPolynomial

/-- The equality consumed by the actual coefficient identity. The
literal projected derivative is injective on its zero-coordinate chart,
because its rank equals the full dimension of the chart. -/
theorem actual_radical_image_dimension_at_border
    {I : Type} [Fintype I] {a b c r L w m : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (p : Fin a) (q : Fin b)
    (bU : Basis I ℂ (rawPairZeroChart p q)) (i : Fin r)
    (hdim : finrank ℂ (rawPairZeroChart p q) = L)
    (hPairDim : finrank ℂ (LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
        (rawPairZeroChart p q).subtype)) = L)
    (hSupport : (actual_static_support_restriction N (x i) (y i) (fun j => (bU j).val)).rank = w)
    (hBorder : m + finrank ℂ (LinearMap.range
      (literalRadicalBorder (x i) (y i) (z i) N (rawPairZeroChart p q))) = L + w) :
    finrank ℂ ((actualRawJ (x i) (y i) (z i) (rawNormal N)
        (rawPairZeroChart p q)).map
        (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp
          (rawPairZeroChart p q).subtype)) = m := by
  let U := rawPairZeroChart p q
  let D := ((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp U.subtype
  let J := actualRawJ (x i) (y i) (z i) (rawNormal N) U
  have hD := LinearMap.finrank_range_add_finrank_ker D
  change finrank ℂ (LinearMap.range D) = L at hPairDim
  rw [hPairDim,hdim] at hD
  have hinj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega :
    finrank ℂ (LinearMap.ker D) = 0))
  have hJ := actual_radical_finrank_from_literal_border (x i) (y i) (z i) N U bU
  rw [hdim,hSupport] at hJ
  dsimp only [U] at hJ
  change finrank ℂ J + _ = _ at hJ
  change finrank ℂ (J.map D) = _
  have hinj' : Function.Injective (D.domRestrict J) := hinj.comp Subtype.val_injective
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj']
  omega

#print axioms actual_radical_image_dimension_at_border
end RectangularH3.SharedSpine.Literal
