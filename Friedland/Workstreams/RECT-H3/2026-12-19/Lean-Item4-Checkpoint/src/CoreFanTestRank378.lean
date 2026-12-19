import CoreFanChargeBridge276

/-! In exact flag incidence it suffices to count the *rank attained*
by the tested record. Neither an auxiliary right inverse nor full
surjectivity onto all tested coordinates is required. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {K U T X W Z Z₀ : Type*} [Field K]
    [AddCommGroup U] [Module K U]
    [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    [AddCommGroup Z₀] [Module K Z₀]

theorem core_fan_test_rank_bound378
    (testRecord : T →ₗ[K] W) (motion : X →ₗ[K] W)
    (aux : T →ₗ[K] X) (flagRead : X →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : testRecord.comp gale=0)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : (flagRead.comp aux).comp gale=chart.toLinearMap.comp dZ)
    (hActual : testRecord + motion.comp aux=0) :
    finrank K (LinearMap.range testRecord)+finrank K (LinearMap.range dZ) ≤ finrank K X := by
  have hInc (t : T) : testRecord t + motion (aux t) = 0 := LinearMap.congr_fun hActual t
  have hTest : LinearMap.range testRecord ≤ LinearMap.range motion := by
    rintro _ ⟨t,rfl⟩
    refine ⟨-aux t,?_⟩
    rw [map_neg]
    calc
      -motion (aux t) = (testRecord t + motion (aux t)) + -motion (aux t) := by rw [hInc,zero_add]
      _ = testRecord t := by simp
  have hFlag : LinearMap.range ((flagRead.comp aux).comp gale) ≤
      (LinearMap.ker motion).map flagRead := by
    rintro _ ⟨u,rfl⟩
    have hv : testRecord (gale u) = 0 := LinearMap.congr_fun hVertical u
    have ha : motion (aux (gale u)) = 0 := by simpa only [hv,zero_add] using hInc (gale u)
    exact ⟨aux (gale u),LinearMap.mem_ker.mpr ha,rfl⟩
  have hd := (Submodule.finrank_mono hFlag).trans
    (Submodule.finrank_map_le flagRead (LinearMap.ker motion))
  rw [hChart,LinearMap.range_comp,LinearEquiv.finrank_map_eq] at hd
  exact (Nat.add_le_add (Submodule.finrank_mono hTest) hd).trans
    motion.finrank_range_add_finrank_ker.le

theorem core_fan_test_rank_obstruction378
    {a b c w g fee overhead : ℕ}
    (hw : 0<w) (hwL : w<L a b) (hg : 0<g) (hE : w+g≤deficit a b c)
    (hFee : coreFanFee276 a b c w g fee)
    (testRecord : T →ₗ[K] W) (motion : X →ₗ[K] W)
    (aux : T →ₗ[K] X) (flagRead : X →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : testRecord.comp gale=0)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : (flagRead.comp aux).comp gale=chart.toLinearMap.comp dZ)
    (hActual : testRecord + motion.comp aux=0)
    (hCharge : 1+expected a b c*w ≤ finrank K (LinearMap.range dZ)+c*(w+g))
    (hSpace : finrank K X ≤ (w+g)*(deficit a b c-(w+g))+overhead)
    (hCost : overhead+fee ≤ finrank K (LinearMap.range testRecord)) :
    CoreFanChargedObstruction206 a b c := by
  have hRank := core_fan_test_rank_bound378 testRecord motion aux flagRead gale hVertical
    dZ chart hChart hActual
  refine ⟨w,g,fee,hw,hwL,hg,hE,?_,hFee⟩
  omega

#print axioms core_fan_test_rank_bound378
#print axioms core_fan_test_rank_obstruction378
end
end RectangularH3.FortyEight.SmallWide
