import ProjectiveStackToStopped140

/-! The only pair directions killed in the radial quotient are literal
coordinate rescalings, once the actual projected two-arm tangent has
dimension a+b-2 and both marks are nonzero. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K A B : Type*} [Field K]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def pairScaling140 (x : A → K) (y : B → K) : (K × K) →ₗ[K] PairVel140 K A B where
  toFun s := (s.1 • x,s.2 • y)
  map_add' u v := by
    simp only [Prod.mk_add_mk, Prod.fst_add,Prod.snd_add,add_smul]
  map_smul' c v := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,Prod.smul_mk,
      RingHom.id_apply]

theorem pair_tangent_range_marker140 (x : A → K) (y : B → K) :
    LinearMap.range (pairTangentLinear140 x y) =
      LinearMap.range (markerTest140 x y).transpose.mulVecLin := by
  classical
  ext w
  constructor
  · rintro ⟨⟨ua,ub⟩,rfl⟩
    exact ⟨Sum.elim ua ub,marker_test_transpose_pair140 x y ua ub⟩
  · rintro ⟨u,rfl⟩
    have hEq : Sum.elim (fun a => u (.inl a)) (fun b => u (.inr b))=u := by
      funext j
      cases j <;> rfl
    refine ⟨⟨fun a => u (.inl a), fun b => u (.inr b)⟩,?_⟩
    change pairTangent139 x y (fun a => u (.inl a)) (fun b => u (.inr b)) =
      (markerTest140 x y).transpose *ᵥ u
    rw [← marker_test_transpose_pair140, hEq]

theorem radial_pair_chart_of_tangent_dim140 (x : A → K) (y : B → K)
    (hx : x≠0) (hy : y≠0) (R : Submodule K (A × B → K))
    (hR : (fun p : A × B => x p.1*y p.2) ∈ R)
    (hDim : finrank K
      ((LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ) + 2 =
        Fintype.card A + Fintype.card B)
    (ua : A → K) (ub : B → K)
    (hu : pairTangent139 x y ua ub ∈ R) :
    ∃ α β : K, ua=α • x ∧ ub=β • y := by
  classical
  let W := R.mkQ.comp (pairTangentLinear140 x y)
  let G := pairScaling140 x y
  have hi : Function.Injective G := by
    obtain ⟨a,ha⟩ : ∃ a, x a≠0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨b,hb⟩ : ∃ b, y b≠0 := by
      by_contra! h
      exact hy (funext h)
    intro s t he
    apply Prod.ext
    · have H := congrFun (congrArg Prod.fst he) a
      change s.1*x a=t.1*x a at H
      exact mul_right_cancel₀ ha H
    · have H := congrFun (congrArg Prod.snd he) b
      change s.2*y b=t.2*y b at H
      exact mul_right_cancel₀ hb H
  have hLe : LinearMap.range G ≤ LinearMap.ker W := by
    rintro _ ⟨s,rfl⟩
    apply LinearMap.mem_ker.mpr
    change R.mkQ (pairTangent139 x y (s.1 • x) (s.2 • y))=0
    rw [show pairTangent139 x y (s.1 • x) (s.2 • y) =
        (s.1+s.2) • (fun p : A × B => x p.1*y p.2) from by
      funext p
      simp only [pairTangent139,Pi.smul_apply,smul_eq_mul]
      ring]
    exact (Submodule.Quotient.mk_eq_zero R).mpr (R.smul_mem _ hR)
  have hD := W.finrank_range_add_finrank_ker
  change finrank K (LinearMap.range (R.mkQ.comp (pairTangentLinear140 x y))) +
      finrank K (LinearMap.ker W) = finrank K ((A → K) × (B → K)) at hD
  rw [LinearMap.range_comp,pair_tangent_range_marker140,Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at hD
  have hG := LinearMap.finrank_range_of_inj hi
  rw [Module.finrank_prod,Module.finrank_self] at hG
  have hEq : LinearMap.range G = LinearMap.ker W :=
    Submodule.eq_of_le_of_finrank_le hLe (by omega)
  have hu' : (ua,ub) ∈ LinearMap.ker W := by
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero R).mpr hu
  rw [← hEq] at hu'
  obtain ⟨⟨α,β⟩,hh⟩ := hu'
  exact ⟨α,β,(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm⟩

#print axioms radial_pair_chart_of_tangent_dim140
end
end RectangularH3.Projective
