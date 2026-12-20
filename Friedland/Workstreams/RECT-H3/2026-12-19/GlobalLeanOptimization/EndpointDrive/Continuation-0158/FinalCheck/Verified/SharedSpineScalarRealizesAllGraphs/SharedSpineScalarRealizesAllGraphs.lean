import SharedSpineScalarJointCutoff
import SharedSpineFullMultibatchScalarNormalRange

namespace RectangularH3.SharedSpine
open Module LinearMap TensorProduct
open scoped TensorProduct

/-- Simultaneously realize all old Q columns as the exact full
projected pair-normal spaces for one actual scalar extension, using the
same physical columns for both Eq.(5)/(6) and the later radial kernel. -/
theorem scalar_realizes_all_prescribed_normal_graphs
    {K Y U I J A : Type} [Field K] [Infinite K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A]
    (F₀ : Y →ₗ[K] U) (F : I → Y →ₗ[K] U) (owner : J → I) (lam : J → K)
    (H : ∀ j : J, (A ⊕ {l : I // l ≠ owner j}) → Dual K U)
    (tail : J → J → A → K)
    (hsep : ∀ i j, owner j = owner i → j ≠ i → lam j ≠ lam i)
    (hH : ∀ i, LinearIndependent K (H i))
    (hHfull : ∀ (i : J) (φ : Dual K U),
      φ ∈ Submodule.span K (Set.range (H i)) ↔ ∀ y, φ (F (owner i) y - lam i • F₀ y) = 0)
    (hJoint : ∀ (j : J) (l : I), l ≠ owner j →
      LinearIndependent K (Sum.elim (fun t => (H j t).comp F₀)
        (fun (t : {i : J // owner i = l} × A) => (H t.1.val (.inl t.2)).comp F₀))) :
    ∃ (mu : J → I → K) (v : J → I → Y),
      ∀ i : J,
        let Q₀ := scalarRow F₀ (fun j : J => (0, (Pi.single j 1 : J → K)))
        let Q := fun l => scalarRow (F l) (fun j => scalarOwnedColumn F₀ F owner lam mu v j l)
        let x := scalarMarkedFirst (owner i) (lam i)
        let y : Y × (J → K) := (0, Pi.single i 1)
        let T := Submodule.span K (Set.range (fun vw : (Option I → K) × (Y × (J → K)) =>
          scalarTangentPreRaw Q₀ Q ((vw.1 ⊗ₜ[K] y) + (x ⊗ₜ[K] vw.2))))
        let ψ : A → Dual K (J → K) := fun a =>
          ∑ j : J, (if owner j = owner i then 0 else tail i j a) • (LinearMap.proj j)
        T.dualAnnihilator = Submodule.span K (Set.range (fun a : A => (H i (.inl a)).coprod (ψ a))) := by
  classical
  obtain ⟨mu,v,hPole,hlKt,hlCut,hCross⟩ := scalar_full_actual_cutoff_and_cross_lifts
    F₀ F owner lam H tail hJoint
  refine ⟨mu,v,?_⟩
  intro i
  let N := Submodule.span K (Set.range (fun a : A => H i (.inl a)))
  let ψ : A → Dual K (J → K) := fun a =>
    ∑ j : J, (if owner j = owner i then 0 else tail i j a) • (LinearMap.proj j)
  let H' : A → Dual K U := fun a => H i (.inl a)
  let b : Basis A K N :=
    Basis.span ((hH i).comp (Sum.inl : A → A ⊕ {l : I // l ≠ owner i}) Sum.inl_injective)
  have hbCol (a : A) : (b a).val = H i (.inl a) := Basis.coe_span_apply _ a
  let t : N →ₗ[K] Dual K (J → K) := b.constr K ψ
  have hCore (r : Dual K U) : r ∈ N ↔
      (∀ x, r (F (owner i) x - lam i • F₀ x) = 0) ∧
      ∀ l, l ≠ owner i → r (F l (v i l) - mu i l • F₀ (v i l)) = 0 := by
    constructor
    · intro hr
      refine ⟨(hHfull i r).mp (Submodule.span_mono ?_ hr),?_⟩
      · rintro _ ⟨a,rfl⟩
        exact ⟨.inl a,rfl⟩
      · intro l hl
        have hh : N ≤ LinearMap.ker (Module.Dual.eval K U (F l (v i l) - mu i l • F₀ (v i l))) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨a,rfl⟩
          exact hlKt i ⟨l,hl⟩ a
        exact hh hr
    · rintro ⟨hp,hv⟩
      obtain ⟨s,hs⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ((hHfull i r).mpr hp)
      have hzero (l : {l : I // l ≠ owner i}) : s (.inr l) = 0 := by
        have ht := congrArg (fun r' : Dual K U => r' (F l.val (v i l.val) - mu i l.val • F₀ (v i l.val))) hs
        rw [Fintype.sum_sum_type] at ht
        simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
          hlKt,hlCut,mul_zero,Finset.sum_const_zero,zero_add,hv l.val l.property] at ht
        simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] using ht
      apply (Submodule.mem_span_range_iff_exists_fun K).mpr
      refine ⟨fun a => s (.inl a),?_⟩
      rw [← hs,Fintype.sum_sum_type]
      simp [hzero]
  have hψ (a : A) (j : J) : ψ a (Pi.single j 1) =
      if owner j = owner i then 0 else tail i j a := by
    simp only [ψ,LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hj : owner j = owner i <;> simp [hj]
    · intro j' _ hne
      by_cases hj : owner j' = owner i <;> simp [hj,Pi.single_eq_of_ne hne]
    · simp
  have hLift (r : N) (j : J) : t r (Pi.single j 1) =
      if owner j = owner i then 0 else r.val (F₀ (v j (owner i))) := by
    let lhs := (Module.Dual.eval K (J → K) (Pi.single j 1)).comp t
    let rhs : Dual K N := if owner j = owner i then 0 else
      (Module.Dual.eval K U (F₀ (v j (owner i)))).comp N.subtype
    have hh : lhs = rhs := by
      apply b.ext
      intro a
      have hb : t (b a) = ψ a := b.constr_basis K ψ a
      have hv : (b a).val = H i (.inl a) := hbCol a
      change (t (b a)) (Pi.single j 1) = _
      rw [hb,hψ]
      by_cases hj : owner j = owner i
      · simp [rhs,hj]
      · simp only [rhs,hj,if_false,LinearMap.comp_apply]
        change tail i j a = (b a).val (F₀ (v j (owner i)))
        rw [hv]
        exact (hCross i j a (Ne.symm hj)).symm
    have hh' := DFunLike.congr_fun hh r
    by_cases hj : owner j = owner i <;> simpa [lhs,rhs,hj] using hh'
  have hmu : ∀ j, owner j ≠ owner i → mu j (owner i) ≠ lam i :=
    fun j hj => hPole j (owner i) (Ne.symm hj) i
  have h := scalar_full_prescribed_normal_space F₀ F owner lam mu v i (hsep i) hmu N t hCore hLift
  dsimp only
  rw [h]
  let M := (Module.dualProdDualEquivDual K U (J → K)).toLinearMap.comp (N.subtype.prod t)
  have hb : Submodule.span K (Set.range b) = ⊤ := b.span_eq
  have hm : LinearMap.range M = Submodule.span K (Set.range (M ∘ b)) := by
    rw [Set.range_comp,Submodule.span_image,hb,Submodule.map_top]
  rw [hm]
  congr 2
  funext a
  change (Module.dualProdDualEquivDual K U (J → K)) ((b a).val,t (b a)) = _
  have ht : t (b a) = ψ a := b.constr_basis K ψ a
  rw [ht, Module.dualProdDualEquivDual_apply,hbCol]

#print axioms scalar_realizes_all_prescribed_normal_graphs
end RectangularH3.SharedSpine
