import CoreFanActualContactRank370

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

/-- An actual tangent relation modulo the marked radial image restores
unique radial coefficients. Only injectivity of the actual radial
coefficient map is required, not a complement or new choice of marks. -/
theorem actual_old_radial_kernel457 {D R V : Type*}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup R] [Module ℂ R]
    [AddCommGroup V] [Module ℂ V]
    (F : D →ₗ[ℂ] V) (rad : R →ₗ[ℂ] V) (hi : Function.Injective rad) :
    let S := range rad
    let q := S.mkQ.comp F
    let total := F.coprod rad
    Nonempty (ker total ≃ₗ[ℂ] ker q) := by
  dsimp only
  let S := range rad
  let q := S.mkQ.comp F
  let total := F.coprod rad
  have hv (v : ker total) : F v.val.1 + rad v.val.2 = 0 :=
    LinearMap.mem_ker.mp v.property
  have hQ (v : ker total) : v.val.1 ∈ ker q := by
    apply LinearMap.mem_ker.mpr
    change S.mkQ (F v.val.1) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact ⟨-v.val.2, (map_neg rad _).trans (add_eq_zero_iff_eq_neg.mp (hv v)).symm⟩
  let proj : ker total →ₗ[ℂ] ker q :=
    ((LinearMap.fst ℂ D R).comp (ker total).subtype).codRestrict _ hQ
  have hpi : Function.Injective proj := by
    intro v w h
    have hp : v.val.1 = w.val.1 := congrArg Subtype.val h
    have hv' : rad v.val.2 + F v.val.1 = 0 := by
      rw [add_comm]
      exact hv v
    have hw' : rad w.val.2 + F w.val.1 = 0 := by
      rw [add_comm]
      exact hv w
    have hr : rad v.val.2 = rad w.val.2 := by
      rw [add_eq_zero_iff_eq_neg.mp hv',add_eq_zero_iff_eq_neg.mp hw',hp]
    exact Subtype.ext (Prod.ext hp (hi hr))
  have hps : Function.Surjective proj := by
    intro d
    have hd := LinearMap.mem_ker.mp d.property
    change S.mkQ (F d.val) = 0 at hd
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hd
    obtain ⟨r,hr⟩ := hd
    refine ⟨⟨(d.val,-r),LinearMap.mem_ker.mpr ?_⟩,Subtype.ext rfl⟩
    change F d.val + rad (-r) = 0
    rw [map_neg,hr,add_neg_cancel]
  exact ⟨LinearEquiv.ofBijective proj ⟨hpi,hps⟩⟩

#print axioms actual_old_radial_kernel457
end RectangularH3.FortyEight.SmallWide
