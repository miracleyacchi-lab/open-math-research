import CoreFanLowWidthAssemble317
import CoreFanRadialIntersection314

/-! In the true rectangular range the radial line cost is derived from
the rank budget, not supplied as an extra generic chart assumption. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

theorem fan_low_actual_core_fans319 {a b c : ℕ} (s : Strict a b c)
    (hE : L a b ≤ deficit a b c)
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (k : ℕ) (hk : 0<k) (hkb : k≤b)
    (e : I ⊕ J ≃ Fiber293 a b c)
    (hD : fanRawPolyDen307 (r:=expected a b c) e ≠ 0)
    (good : (Arm293 a b c (expected a b c) ⊕ J → ℂ) → Prop) (hg : Generic good)
    (hwidth : ∀ u, good u → ∀ i,
      let R := rawRadialSpan313 (u ∘ Sum.inl)
      let S := extendedContact308 Sum.inl (fanRawWord307 e) u
      let T := rawPairTangent313 (u ∘ Sum.inl) i
      L a b - finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) ≤ b-k) :
    ∃ d : Fin (expected a b c) → ℕ,
      ∃ Q : ∀ i, Matrix (Fin (d i)) (Fin b)
        (MvPolynomial (Arm293 a b c (expected a b c) ⊕ J) ℂ),
      Generic (fun u => (good u ∧ eval u (fanRawPolyDen307 e) ≠ 0) ∧ ∀ i,
        ker ((Q i).map (eval u)).mulVecLin = extendedLow309 Sum.inl (fanRawWord307 e) u i ∧
        ∀ t : Fin (k-1) ↪ {j : Fin (expected a b c) // j ≠ i},
          LinearIndependent ℂ (fun q => ((Q i).map (eval u)).mulVecLin
            ((literalMarkOf294 (u ∘ Sum.inl)).y (t q).val))) := by
  have ha : 0 < a := by have := s.first; omega
  have hb : 0 < b := ha.trans_le s.ordered₁
  have hbudget := fan_radial_offaxis_capacity313 s hE
  have hR := fan_radial_intersection_budget314 (c:=c) ha hb hbudget
    (Function.Embedding.inl : Arm293 a b c (expected a b c) ↪ _ ⊕ J)
  exact fan_low_transverse_of_width317 (fan_expected_ge_second_axis307 s) k hk hkb e hD
    ⟨0,ha⟩ ⟨0,hb⟩ good hg hwidth hR

#print axioms fan_low_actual_core_fans319
end
end RectangularH3.FortyEight.SmallWide
