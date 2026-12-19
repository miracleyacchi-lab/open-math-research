import CoreFanActualZeroWidths432

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module

/-- A single actual pure-first velocity is outside the marked radials.
This proves nonzero width at a zero-contact mark on the generic
radial-intersection chart, without asserting an exact tangent rank. -/
theorem actual_quotient_tangent_positive433 {a b c r : ℕ}
    (u : Arm293 a b c r → ℂ) (i : Fin r) (x₀ x₁ : Fin a) (y₀ : Fin b)
    (hn : x₁ ≠ x₀)
    (hx : (literalMarkOf294 u).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 u).y i y₀ ≠ 0)
    (hR : rawRadialSpan313 u ⊓ rawPairTangent313 u i = ℂ ∙ literalRadial302 u i) :
    0 < finrank ℂ ((rawPairTangent313 u i).map (rawRadialSpan313 u).mkQ) := by
  let R := rawRadialSpan313 u
  let T := rawPairTangent313 u i
  let v : PairArm300 a b → ℂ := Sum.elim (Pi.single x₁ 1) 0
  let w := (pairPoly300 (c:=c) i).map (eval u) *ᵥ v
  have hw : w ∈ T := ⟨v,rfl⟩
  have hw₀ : w (x₀,y₀) = 0 := by
    change ((pairPoly300 i).map (eval u) *ᵥ v) (x₀,y₀) = 0
    rw [pair_tangent_eval300]
    simp [v,Ne.symm hn]
  have hw₁ : w (x₁,y₀) = (literalMarkOf294 u).y i y₀ := by
    change ((pairPoly300 i).map (eval u) *ᵥ v) (x₁,y₀) = _
    rw [pair_tangent_eval300]
    simp [v]
  have hNR : w ∉ R := by
    intro h
    have hh : w ∈ R ⊓ T := ⟨h,hw⟩
    rw [show R ⊓ T = ℂ ∙ literalRadial302 u i from hR] at hh
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hh
    have h0 := congrFun hk (x₀,y₀)
    change k * ((literalMarkOf294 u).x i x₀ * (literalMarkOf294 u).y i y₀) = w (x₀,y₀) at h0
    rw [hw₀,mul_eq_zero] at h0
    have hk₀ := h0.resolve_right (mul_ne_zero hx hy)
    rw [hk₀,zero_smul] at hk
    have h1 := congrFun hk (x₁,y₀)
    rw [hw₁] at h1
    exact hy h1.symm
  change 0 < finrank ℂ (T.map R.mkQ)
  apply Nat.pos_of_ne_zero
  intro hz
  have hb := Submodule.finrank_eq_zero.mp hz
  have hm : R.mkQ w ∈ T.map R.mkQ := Submodule.mem_map_of_mem hw
  rw [hb,Submodule.mem_bot,← LinearMap.mem_ker,Submodule.ker_mkQ] at hm
  exact hNR hm

#print axioms actual_quotient_tangent_positive433
end RectangularH3.FortyEight.SmallWide
