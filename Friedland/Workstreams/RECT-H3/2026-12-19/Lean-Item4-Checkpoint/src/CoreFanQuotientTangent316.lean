import CoreFanLowChartBudget313
import CoreFanLowWidth315

/-! Two independent radial factor velocities vanish in the physical
quotient. Hence the true marked tangent has dimension at most L,
which suffices for the low-contact branch. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module
noncomputable section

theorem fan_quotient_pair_tangent_le316 {a b c r : ℕ}
    (x : Arm293 a b c r → ℂ) (i : Fin r) (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 x).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 x).y i y₀ ≠ 0) :
    finrank ℂ ((rawPairTangent313 x i).map (rawRadialSpan313 x).mkQ) ≤ L a b := by
  let F := ((pairPoly300 i).map (eval x)).mulVecLin
  let R := rawRadialSpan313 x
  let q := R.mkQ.comp F
  let u : PairArm300 a b → ℂ := Sum.elim ((literalMarkOf294 x).x i) 0
  let v : PairArm300 a b → ℂ := Sum.elim 0 ((literalMarkOf294 x).y i)
  have hr : literalRadial302 x i ∈ R := Submodule.subset_span ⟨i,rfl⟩
  have hu : F u = literalRadial302 x i := by
    funext p
    change ((pairPoly300 i).map (eval x) *ᵥ u) p = _
    rw [pair_tangent_eval300]
    simp [u,literalRadial302]
  have hv : F v = literalRadial302 x i := by
    funext p
    change ((pairPoly300 i).map (eval x) *ᵥ v) p = _
    rw [pair_tangent_eval300]
    simp [v,literalRadial302]
  have hqu : u ∈ ker q := by
    apply mem_ker.mpr
    change R.mkQ (F u) = 0
    rw [hu,← mem_ker,Submodule.ker_mkQ]
    exact hr
  have hqv : v ∈ ker q := by
    apply mem_ker.mpr
    change R.mkQ (F v) = 0
    rw [hv,← mem_ker,Submodule.ker_mkQ]
    exact hr
  let s : ℂ × ℂ →ₗ[ℂ] (PairArm300 a b → ℂ) :=
    (LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v
  let t : ℂ × ℂ →ₗ[ℂ] ker q := s.codRestrict _ (fun z =>
    (ker q).add_mem ((ker q).smul_mem z.1 hqu) ((ker q).smul_mem z.2 hqv))
  have hti : Function.Injective t := by
    intro z z' he
    have h₁ := congrArg (fun w : ker q => w.val (.inl x₀)) he
    have h₂ := congrArg (fun w : ker q => w.val (.inr y₀)) he
    have h₁' : z.1 * (literalMarkOf294 x).x i x₀ = z'.1 * (literalMarkOf294 x).x i x₀ := by
      simpa [t,s,u,v] using h₁
    have h₂' : z.2 * (literalMarkOf294 x).y i y₀ = z'.2 * (literalMarkOf294 x).y i y₀ := by
      simpa [t,s,u,v] using h₂
    exact Prod.ext (mul_right_cancel₀ hx h₁') (mul_right_cancel₀ hy h₂')
  have hK : 2 ≤ finrank ℂ (ker q) := by
    simpa only [Module.finrank_prod,Module.finrank_self] using
      LinearMap.finrank_le_finrank_of_injective (f:=t) hti
  have hrk := q.finrank_range_add_finrank_ker
  have hrk' : finrank ℂ (range q) + finrank ℂ (ker q) = a+b := by
    simpa only [Module.finrank_fintype_fun_eq_card,PairArm300,Fintype.card_sum,Fintype.card_fin] using hrk
  change finrank ℂ ((range F).map R.mkQ) ≤ L a b
  rw [← LinearMap.range_comp]
  change finrank ℂ (range q) ≤ L a b
  unfold L
  omega

theorem fan_quotient_low_width316 {a b c r : ℕ}
    (x : Arm293 a b c r → ℂ) (i : Fin r) (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 x).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 x).y i y₀ ≠ 0)
    (S : Submodule ℂ (Fin a × Fin b → ℂ)) {k w : ℕ}
    (hk : 0<k) (hkb : k≤b)
    (hw : let R := rawRadialSpan313 x
          let T := rawPairTangent313 x i
          finrank ℂ (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) = w)
    (hLow : L a b - w ≤ b-k) :
    let R := rawRadialSpan313 x
    let T := rawPairTangent313 x i
    (k-1) + finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) + 1 ≤ b := by
  dsimp only at hw ⊢
  have hT := fan_quotient_pair_tangent_le316 x i x₀ y₀ hx hy
  have he := fan_contact_intersection_of_width315
    (S.map (rawRadialSpan313 x).mkQ) ((rawPairTangent313 x i).map (rawRadialSpan313 x).mkQ)
  rw [hw] at he
  omega

#print axioms fan_quotient_pair_tangent_le316
#print axioms fan_quotient_low_width316
end
end RectangularH3.FortyEight.SmallWide
