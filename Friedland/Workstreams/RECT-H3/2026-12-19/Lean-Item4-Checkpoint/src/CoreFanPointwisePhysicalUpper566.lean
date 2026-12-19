import CoreFanPhysicalHighChargedSeed393

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

/-- A choice of a flag jet separately for each physical direction suffices:
there is no need to choose a global linear family of auxiliary sections. -/
theorem physical_pointwise_rank_upper566 {K U T X W Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (R : T →ₗ[K] W) (motion : X →ₗ[K] W) (flag : X →ₗ[K] Z) (dZ : U →ₗ[K] Z)
    (hReal : ∀ v, ∃ x, R v+motion x=0)
    (hVertical : ∀ u, ∃ x, motion x=0 ∧ flag x=dZ u) :
    finrank K (range R)+finrank K (range dZ)≤finrank K X := by
  have hR : range R≤range motion := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx⟩ := hReal v
    exact ⟨-x,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hx).symm⟩
  have hZ : range dZ≤(ker motion).map flag := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨x,hx,hFlag⟩ := hVertical u
    exact ⟨x,mem_ker.mpr hx,hFlag⟩
  exact (Nat.add_le_add (Submodule.finrank_mono hR)
    ((Submodule.finrank_mono hZ).trans (Submodule.finrank_map_le _ _))).trans
      motion.finrank_range_add_finrank_ker.le

/-- The charged high-contact endpoint with pointwise witness jets of the
same incidence, and the vertical readout in the actual radial quotient. -/
theorem physical_high_charged_pointwise566
    {a b c w g k p s B : ℕ} {O T U X Z C H : Type} [Fintype C]
    [Fintype O] [DecidableEq O]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Z] [Module ℂ Z]
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hk : k ≤ L a b-w) (hCell : Fintype.card C = k*(L a b-k+1))
    (hFee : coreFanFee276 a b c w g (k*(L a b-w-k+1)*g))
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (L₀ : Fin k → Matrix (Fin B) O ℂ)
    (J : T →ₗ[ℂ] (((ReserveNonmark192 mark s × O) → ℂ) ×
      range (fanPrivateProject344 F L₀))) (hJ : Function.Surjective J)
    (cells : C ↪ PhysicalMixedCell387 mark s B) (owner : C → H)
    (test : H → (O → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (ht : ∀ i, Function.Surjective (test i))
    (motion : X →ₗ[ℂ] (C → Fin g → ℂ)) (flag : X →ₗ[ℂ] Z) (dZ : U →ₗ[ℂ] Z)
    (hReal : ∀ v, ∃ x,
      physicalRestoredHighDeriv390 mark F L₀ J cells owner test v + motion x=0)
    (hVertical : ∀ u, ∃ x, motion x=0 ∧ flag x=dZ u)
    (hCharge : 1+expected a b c*w ≤ finrank ℂ (range dZ)+c*(w+g))
    (hSpace : finrank ℂ X ≤ (w+g)*(deficit a b c-(w+g))+k*w*g) :
    CoreFanChargedObstruction206 a b c := by
  have hRank := physical_pointwise_rank_upper566 _ motion flag dZ hReal hVertical
  rw [physical_restored_high_test_rank390 mark F L₀ J hJ cells owner test ht,hCell] at hRank
  have hCost := fan_high_net_cost277 (g:=g) (by omega : w+1≤L a b) hk
  refine ⟨w,g,_,hw,hwL,hg,hE,?_,hFee⟩
  omega

#print axioms physical_pointwise_rank_upper566
#print axioms physical_high_charged_pointwise566
end
end RectangularH3.FortyEight.SmallWide
