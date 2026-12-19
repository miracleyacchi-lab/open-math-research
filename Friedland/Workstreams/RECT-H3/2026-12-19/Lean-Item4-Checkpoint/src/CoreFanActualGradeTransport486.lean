import CoreFanActualCoefficientExchange482

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module

/-- Width in the relative quotient equals width in the original ambient
quotient. The two images are identified by an injective quotient map. -/
theorem actual_grade_transport486 {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B U : Submodule ℂ V) (hUA : U ≤ A) :
    let D := B.comap A.subtype
    finrank ℂ ((U.comap A.subtype).map D.mkQ) =
      finrank ℂ (U.map B.mkQ) := by
  dsimp only
  let D := B.comap A.subtype
  let q := D.mapQ B A.subtype le_rfl
  have hq : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro z hz
    obtain ⟨u,rfl⟩ := D.mkQ_surjective z
    have hh : B.mkQ (u : V) = 0 := LinearMap.mem_ker.mp hz
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hh
    rw [Submodule.mem_bot,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hh
  have hmap : ((U.comap A.subtype).map D.mkQ).map q = U.map B.mkQ := by
    rw [← Submodule.map_comp]
    have h := Submodule.mapQ_mkQ D B A.subtype (h:=le_rfl)
    rw [h]
    rw [Submodule.map_comp,Submodule.map_comap_subtype,inf_eq_right.mpr hUA]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective q hq _).finrank_eq

#print axioms actual_grade_transport486
end RectangularH3.FortyEight.SmallWide
