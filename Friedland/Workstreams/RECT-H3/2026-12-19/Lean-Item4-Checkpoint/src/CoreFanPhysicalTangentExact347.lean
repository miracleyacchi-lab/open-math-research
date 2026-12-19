import CoreFanQuotientTangent316
import CoreFanRadialIntersection314

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

/-- Exactly two radial velocities are discarded: with the proven
one-dimensional radial intersection, no extra dimension is lost. -/
theorem physical_literal_tangent_exact347 {a b c r : ℕ}
    (z : Arm293 a b c r → ℂ) (i : Fin r) (p : Fin a) (q : Fin b)
    (hp : (literalMarkOf294 z).x i p ≠ 0) (hq : (literalMarkOf294 z).y i q ≠ 0)
    (hR : rawRadialSpan313 z ⊓ rawPairTangent313 z i = ℂ ∙ literalRadial302 z i) :
    finrank ℂ ((rawPairTangent313 z i).map (rawRadialSpan313 z).mkQ) = L a b := by
  let x := (literalMarkOf294 z).x i
  let y := (literalMarkOf294 z).y i
  let R := rawRadialSpan313 z
  let F := ((pairPoly300 i).map (eval z)).mulVecLin
  let G := R.mkQ.comp F
  let u : PairArm300 a b → ℂ := Sum.elim x 0
  let v : PairArm300 a b → ℂ := Sum.elim 0 y
  let E : ℂ × ℂ →ₗ[ℂ] (PairArm300 a b → ℂ) :=
    (LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v
  have hK : ker G ≤ range E := by
    intro w hw
    have hFw : F w ∈ R := by
      rw [← Submodule.ker_mkQ R]
      exact mem_ker.mpr (mem_ker.mp hw)
    have h : F w ∈ ℂ ∙ literalRadial302 z i := by
      rw [← hR]
      exact ⟨hFw,⟨w,rfl⟩⟩
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp h
    have he (j : Fin a) (l : Fin b) :
        w (.inl j) * y l + x j * w (.inr l) = s * (x j * y l) := by
      have hst := congrFun hs (j,l)
      change s * (x j * y l) = (((pairPoly300 i).map (eval z)) *ᵥ w) (j,l) at hst
      rw [pair_tangent_eval300] at hst
      exact hst.symm
    let c₁ := s - w (.inr q) / y q
    let c₂ := s - w (.inl p) / x p
    have H₁ (j : Fin a) : w (.inl j) = c₁ * x j := by
      apply (mul_left_inj' hq).mp
      change w (.inl j) * y q = c₁ * x j * y q
      unfold c₁
      rw [show (s - w (Sum.inr q) / y q) * x j * y q =
        s * (x j * y q) - x j * w (.inr q) by field_simp [show y q ≠ 0 from hq]]
      linear_combination he j q
    have H₂ (l : Fin b) : w (.inr l) = c₂ * y l := by
      apply (mul_right_inj' hp).mp
      change x p * w (.inr l) = x p * (c₂ * y l)
      unfold c₂
      rw [show x p * ((s - w (Sum.inl p) / x p) * y l) =
        s * (x p * y l) - w (.inl p) * y l by field_simp [show x p ≠ 0 from hp]]
      linear_combination he p l
    refine ⟨(c₁,c₂),funext fun t => ?_⟩
    rcases t with j | l
    · simpa [E,u,v] using (H₁ j).symm
    · simpa [E,u,v] using (H₂ l).symm
  have hk : finrank ℂ (ker G) ≤ 2 :=
    (Submodule.finrank_mono hK).trans (by
      simpa [Module.finrank_prod] using LinearMap.finrank_range_le E)
  have hrk : finrank ℂ (range G) + finrank ℂ (ker G) = a+b := by
    simpa only [Module.finrank_fintype_fun_eq_card,PairArm300,Fintype.card_sum,Fintype.card_fin]
      using G.finrank_range_add_finrank_ker
  have hupp := fan_quotient_pair_tangent_le316 z i p q hp hq
  have hEq : (rawPairTangent313 z i).map R.mkQ = range G := by
    change (range F).map R.mkQ = range (R.mkQ.comp F)
    rw [LinearMap.range_comp]
  rw [hEq]
  rw [show rawRadialSpan313 z = R from rfl,hEq] at hupp
  apply le_antisymm hupp
  change a + b - 2 ≤ finrank ℂ (range G)
  apply Nat.sub_le_of_le_add
  rw [← hrk]
  exact Nat.add_le_add_left hk _

/-- The dimension input for the common record is the literal width
complement, with no loss from an extra radial gauge. -/
theorem physical_literal_intersection_exact347 {a b c r : ℕ}
    (z : Arm293 a b c r → ℂ) (i : Fin r) (p : Fin a) (q : Fin b)
    (hp : (literalMarkOf294 z).x i p ≠ 0) (hq : (literalMarkOf294 z).y i q ≠ 0)
    (hR : rawRadialSpan313 z ⊓ rawPairTangent313 z i = ℂ ∙ literalRadial302 z i)
    (S : Submodule ℂ (Fin a × Fin b → ℂ)) :
    let R := rawRadialSpan313 z
    let T := rawPairTangent313 z i
    finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) =
      L a b - finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) := by
  dsimp only
  have he := fan_contact_intersection_of_width315 (S.map (rawRadialSpan313 z).mkQ)
    ((rawPairTangent313 z i).map (rawRadialSpan313 z).mkQ)
  rw [physical_literal_tangent_exact347 z i p q hp hq hR] at he
  omega

#print axioms physical_literal_tangent_exact347
#print axioms physical_literal_intersection_exact347
end
end RectangularH3.FortyEight.SmallWide
