import ProjectiveTangentOpen141

/-! Full actual radial rank forces nonzero marked factors; the two
literal rescalings then bound each marked projective tangent by a+b-2. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def pairScalingUpper141 (x : A → K) (y : B → K) : (K × K) →ₗ[K] PairVel140 K A B where
  toFun s := (s.1 • x,s.2 • y)
  map_add' u v := by
    simp only [Prod.mk_add_mk, Prod.fst_add,Prod.snd_add,add_smul]
  map_smul' c v := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,Prod.smul_mk,
      RingHom.id_apply]

omit [Fintype I] in
theorem projected_marker_tangent_upper141 (x : A → K) (y : B → K)
    (hx : x≠0) (hy : y≠0) (R : Submodule K (A × B → K))
    (hR : (fun p : A × B => x p.1*y p.2) ∈ R) :
    finrank K ((LinearMap.range (markerTest140 x y).transpose.mulVecLin).map R.mkQ) + 2
      ≤ Fintype.card A+Fintype.card B := by
  classical
  let W := R.mkQ.comp (pairTangentLinear140 x y)
  let G := pairScalingUpper141 x y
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
  have hGK := Submodule.finrank_mono hLe
  omega

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem actual_radial_rank_injective141 (s : MarkedState141 K I A B C)
    (hRad : Fintype.card I ≤ (radialReadout141 s).rank) :
    Function.Injective (radialLinear140 s.x s.y) := by
  classical
  let M := (radialReadout141 s).mulVecLin
  have h := M.finrank_range_add_finrank_ker
  change (radialReadout141 s).rank+finrank K (LinearMap.ker M) = _ at h
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hbot : LinearMap.ker M = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp hbot

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem actual_radial_rank_nonzero141 (s : MarkedState141 K I A B C)
    (hRad : Fintype.card I ≤ (radialReadout141 s).rank) (i : I) :
    s.x i≠0 ∧ s.y i≠0 := by
  classical
  have hi := actual_radial_rank_injective141 s hRad
  have h (hx : s.x i=0 ∨ s.y i=0) : False := by
    have h0 : radialLinear140 s.x s.y (Pi.single i 1)=radialLinear140 s.x s.y 0 := by
      rw [map_zero]
      funext p
      simp only [radialLinear140,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,
        mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.zero_apply]
      rcases hx with hx|hy
      · simp [hx]
      · simp [hy]
    have H := congrFun (hi h0) i
    simp at H
  exact ⟨fun hx => h (.inl hx),fun hy => h (.inr hy)⟩

theorem actual_radial_rank_marker_long141 (s : MarkedState141 K I A B C)
    (hRad : Fintype.card I ≤ (radialReadout141 s).rank) (i : I) :
    finrank K ((LinearMap.range (markerTest140 (s.x i) (s.y i)).transpose.mulVecLin).map
      (actualRadialSpan139 s.x s.y).mkQ) + 2 ≤ Fintype.card A+Fintype.card B := by
  obtain ⟨hx,hy⟩ := actual_radial_rank_nonzero141 s hRad i
  exact projected_marker_tangent_upper141 (s.x i) (s.y i) hx hy _
    (Submodule.subset_span ⟨i,rfl⟩)

#print axioms actual_radial_rank_marker_long141
end
end RectangularH3.Projective
