import CoreFanPhysicalWidthBranch510
import CoreFanPhysicalSectionJet617

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial Filter RectangularH3.Contact
open scoped Topology
noncomputable section

def actualQuotientRead618 {a b : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Q → ℂ)) :
    (Q → ℂ) →ₗ[ℂ] (Fin a × Fin b → ℂ) :=
  (dotProductEquiv ℂ (Fin a × Fin b)).symm.toLinearMap.comp
    (M.dualMap.comp (dotProductEquiv ℂ Q).toLinearMap)

theorem actual_quotient_coefficient_dim618 {a b c r : ℕ} {σ Q : Type*}
    [Fintype Q] [DecidableEq Q]
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (M : (Fin a × Fin b → ℂ) →ₗ[ℂ] (Q → ℂ)) (hM : Function.Surjective M)
    (hKer : ker M=rawRadialSpan313 (x ∘ inc)) (U : Finset (Fin r)) :
    finrank ℂ ((actualCoefficient460 inc f x U).comap (actualQuotientRead618 M)) =
      finrank ℂ (actualCoefficient460 inc f x U) := by
  classical
  let D := dotProductEquiv ℂ (Fin a × Fin b)
  let T := actualQuotientRead618 M
  let K := actualCoefficient460 inc f x U
  have hTi : Function.Injective T :=
    D.symm.injective.comp ((LinearMap.dualMap_injective_of_surjective hM).comp
      (dotProductEquiv ℂ Q).injective)
  have hK : K≤range T := by
    intro z hz
    have hz' : D z∈(extendedContact308 inc f x).dualAnnihilator := hz.1
    have hrad := fan_actual_contact_contains_radial320 inc f x
    have hD : D z∈range M.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,hKer]
      exact (Submodule.mem_dualAnnihilator _).mpr fun u hu =>
        (Submodule.mem_dualAnnihilator _).mp hz' u (hrad hu)
    obtain ⟨l,hl⟩ := hD
    refine ⟨(dotProductEquiv ℂ Q).symm l,?_⟩
    change D.symm (M.dualMap ((dotProductEquiv ℂ Q) ((dotProductEquiv ℂ Q).symm l)))=z
    rw [LinearEquiv.apply_symm_apply,hl,LinearEquiv.symm_apply_apply]
  change finrank ℂ (K.comap T)=finrank ℂ K
  rw [(Submodule.equivMapOfInjective T hTi (K.comap T)).finrank_eq,
    Submodule.map_comap_eq,inf_eq_right.mpr hK]

set_option maxHeartbeats 450000 in
theorem actual_quotient_flag_dimensions_eventual618 {a b c r : ℕ} {I J Q : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype Q] [DecidableEq Q]
    (e : I ⊕ J ≃ Fiber293 a b c) (hD : fanRawPolyDen307 (r:=r) e≠0) (hr : 0<r) :
    ∃ w g, ∃ q : MvPolynomial (Arm293 a b c r ⊕ J) ℂ, q≠0 ∧
      ∀ (x : ℂ → Arm293 a b c r ⊕ J → ℂ) (N : ℂ → (Fin a × Fin b → ℂ) →ₗ[ℂ] (Q → ℂ)),
        ContinuousAt x 0 → eval (x 0) q≠0 →
        (∀ᶠ t in 𝓝 (0:ℂ), Function.Surjective (N t) ∧ ker (N t)=rawRadialSpan313 (x t ∘ Sum.inl)) →
        ∀ᶠ t in 𝓝 (0:ℂ),
          let K := actualCoefficient460 Sum.inl (fanRawWord307 e) (x t)
          let C := actualQuotientRead618 (N t)
          finrank ℂ ((K ∅).comap C)=w+g ∧
          ∀ i : Fin r, finrank ℂ ((K {i}).comap C)=g := by
  classical
  obtain ⟨w,g,q,hq,hOpen⟩ := actual_physical_width_branch510 e hD hr
  refine ⟨w,g,q,hq,?_⟩
  intro x N hX hx hN
  filter_upwards [eval_principal_eventually617 q x hX hx,hN] with t ht ⟨hSurj,hKer⟩
  dsimp only
  let f := fanRawWord307 (r:=r) e
  let K := actualCoefficient460 Sum.inl f (x t)
  obtain ⟨h0,_,hW⟩ := hOpen (x t) ht
  have hEmpty : finrank ℂ (K ∅)=w+g := by
    change finrank ℂ (K (originalMarkedPrefix488 r 0))=w+g at h0
    rwa [show originalMarkedPrefix488 r 0=∅ by simp [originalMarkedPrefix488]] at h0
  have hSingle (i : Fin r) : finrank ℂ (K {i})=g := by
    have h := actual_coefficient_physical_width509 Sum.inl f (x t) i
    dsimp only at h hW
    rw [hW i,hEmpty] at h
    change finrank ℂ (K {i})+w=w+g at h
    omega
  refine ⟨?_,fun i => ?_⟩
  · exact (actual_quotient_coefficient_dim618 Sum.inl f _ _ hSurj hKer ∅).trans hEmpty
  · exact (actual_quotient_coefficient_dim618 Sum.inl f _ _ hSurj hKer {i}).trans (hSingle i)

#print axioms actual_quotient_flag_dimensions_eventual618
end
end RectangularH3.FortyEight.SmallWide
