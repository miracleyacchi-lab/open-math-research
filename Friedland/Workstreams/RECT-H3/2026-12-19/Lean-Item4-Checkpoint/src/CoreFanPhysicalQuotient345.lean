import CoreFanPhysicalActualTransport344
import CoreFanPhysicalLowGauge322

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

private theorem physical_quotient_intersection345
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (E : M ≃ₗ[ℂ] N) (R S T : Submodule ℂ M) :
    let R' := R.map E.toLinearMap
    finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) =
      finrank ℂ ↥((S.map E.toLinearMap).map R'.mkQ ⊓
        (T.map E.toLinearMap).map R'.mkQ) := by
  let R' := R.map E.toLinearMap
  have hmap : R ≤ R'.comap E.toLinearMap := by
    intro x hx
    exact ⟨x,hx,rfl⟩
  let F := R.mapQ R' E.toLinearMap hmap
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro z hz
    obtain ⟨x,rfl⟩ := R.mkQ_surjective z
    have h0 : R'.mkQ (E x) = 0 := mem_ker.mp hz
    have h1 : E x ∈ R' := by rwa [← Submodule.ker_mkQ R', mem_ker]
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at h1
    rw [Submodule.mem_bot]
    rwa [← mem_ker, Submodule.ker_mkQ]
  have hm (V : Submodule ℂ M) :
      (V.map R.mkQ).map F = (V.map E.toLinearMap).map R'.mkQ := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (fun g => V.map g) (Submodule.mapQ_mkQ R R' E.toLinearMap (h := hmap))
  have hi : (S.map R.mkQ ⊓ T.map R.mkQ).map F =
      (S.map R.mkQ).map F ⊓ (T.map R.mkQ).map F := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩
    · rintro ⟨⟨x,hx,hz⟩,⟨y,hy,hyz⟩⟩
      have hxy := hF (hz.trans hyz.symm)
      exact ⟨x,⟨hx,by rwa [hxy]⟩,hz⟩
  change _ = finrank ℂ ↥((S.map E.toLinearMap).map R'.mkQ ⊓
    (T.map E.toLinearMap).map R'.mkQ)
  rw [← hm S, ← hm T, ← hi]
  exact (Submodule.equivMapOfInjective F hF _).finrank_eq

/-- The quotient contact dimension from the literal mark configuration
supplies precisely the missing input to the normalized low charge. -/
theorem physical_extended_dimension345 {a b c r : ℕ} {σ U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (i : Fin r) (p : U) (q : V)
    (P : (Fin a → ℂ) ≃ₗ[ℂ] (U → ℂ)) (Q : (Fin b → ℂ) ≃ₗ[ℂ] (V → ℂ))
    (hp : P ((literalMarkOf294 (z ∘ e)).x i) = Pi.single p 1)
    (hq : Q ((literalMarkOf294 (z ∘ e)).y i) = Pi.single q 1) :
    let S := extendedContact308 e f z
    let R := rawRadialSpan313 (z ∘ e)
    let T := rawPairTangent313 (z ∘ e) i
    let E := physicalCurry344.trans (physicalMatrixTransport342 P Q)
    finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) ≤
      finrank ℂ ↥(literalCrossDomain320 p q (S.map E.toLinearMap)) := by
  dsimp only
  let S := extendedContact308 e f z
  let R := rawRadialSpan313 (z ∘ e)
  let T := rawPairTangent313 (z ∘ e) i
  let E := physicalCurry344.trans (physicalMatrixTransport342 P Q)
  change finrank ℂ ↥(S.map R.mkQ ⊓ T.map R.mkQ) ≤
    finrank ℂ ↥(literalCrossDomain320 p q (S.map E.toLinearMap))
  rw [physical_quotient_intersection345 E R S T]
  have hRS : R ≤ S := le_sup_right
  have hT : T.map E.toLinearMap = range (literalCrossMap320 p q) := by
    have step (uv : PairArm300 a b → ℂ) :
        E (((pairPoly300 i).map (eval (z ∘ e))).mulVecLin uv) =
        literalCrossMap320 p q (P (uv ∘ Sum.inl),Q (uv ∘ Sum.inr)) := by
      unfold E
      rw [LinearEquiv.trans_apply]
      have hcur : physicalCurry344 (((pairPoly300 i).map (eval (z ∘ e))).mulVecLin uv) =
          fun ma mb =>
            (literalMarkOf294 (z ∘ e)).x i ma * uv (.inr mb) +
            uv (.inl ma) * (literalMarkOf294 (z ∘ e)).y i mb := by
        funext ma mb
        change ((pairPoly300 i).map (eval (z ∘ e)) *ᵥ uv) (ma,mb) = _
        rw [pair_tangent_eval300]
        exact add_comm _ _
      rw [hcur]
      exact physicalMatrixTransport_cross342 P Q _ _ _ _ p q hp hq
    ext w
    constructor
    · rintro ⟨v,⟨uv,rfl⟩,hw⟩
      exact ⟨(P (uv ∘ Sum.inl),Q (uv ∘ Sum.inr)),(step uv).symm.trans hw⟩
    · rintro ⟨v,rfl⟩
      let uv := Sum.elim (P.symm v.1) (Q.symm v.2)
      refine ⟨_,⟨uv,rfl⟩,?_⟩
      change E (((pairPoly300 i).map (eval (z ∘ e))).mulVecLin uv) = _
      rw [step uv]
      simp [uv,Function.comp_def]
  rw [hT]
  apply physical_low_gauge_finrank322 p q _ _ (Submodule.map_mono hRS)
  have hrad : literalRadial302 (z ∘ e) i ∈ R := Submodule.subset_span ⟨i,rfl⟩
  refine ⟨literalRadial302 (z ∘ e) i,hrad,?_⟩
  change physicalMatrixTransport342 P Q
    (fun ma mb => (literalMarkOf294 (z ∘ e)).x i ma *
      (literalMarkOf294 (z ∘ e)).y i mb) = _
  rw [physicalMatrixTransport_prod342, hp, hq]
  funext ma mb
  by_cases ha : p = ma <;> by_cases hb : q = mb <;>
    simp [ha,hb,eq_comm]

#print axioms physical_extended_dimension345
end
end RectangularH3.FortyEight.SmallWide
