import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The raw contact dimension differs from the official quotient contact
only by the actual radial intersection in that marked tangent plane. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem fan_radial_contact_rank311 [FiniteDimensional K V]
    (R S T : Submodule K V) (hRS : R ≤ S) :
    finrank K ↥(S ⊓ T) =
      finrank K ↥(S.map R.mkQ ⊓ T.map R.mkQ) + finrank K ↥(R ⊓ T) := by
  let A := S ⊓ T
  let B := R ⊓ T
  let F := R.mkQ.domRestrict A
  have hBA : B ≤ A := inf_le_inf_right _ hRS
  have hmap : A.map R.mkQ = S.map R.mkQ ⊓ T.map R.mkQ := by
    apply le_antisymm
    · exact Submodule.map_inf_le _
    · rintro z ⟨⟨s,hs,hsz⟩,⟨t,ht,htz⟩⟩
      have hst : s - t ∈ R := by
        rw [← Submodule.ker_mkQ R, LinearMap.mem_ker, map_sub, hsz, htz, sub_self]
      have htS : t ∈ S := by
        have H := S.sub_mem hs (hRS hst)
        simpa only [sub_sub_cancel] using H
      exact ⟨t,⟨htS,ht⟩,htz⟩
  have hK : ker F = B.comap A.subtype := by
    ext z
    have ht : (z : V) ∈ T := z.property.2
    simp only [F,LinearMap.ker_domRestrict,Submodule.ker_mkQ,Submodule.mem_comap,
      Submodule.subtype_apply,B,Submodule.mem_inf,ht,and_true]
  have hD : finrank K (ker F) = finrank K B := by
    rw [hK]
    exact (Submodule.comapSubtypeEquivOfLe hBA).finrank_eq
  have hF := F.finrank_range_add_finrank_ker
  rw [show range F = A.map R.mkQ from LinearMap.range_domRestrict A R.mkQ,hmap,hD] at hF
  exact hF.symm

theorem fan_radial_low_budget311 [FiniteDimensional K V]
    (R S T : Submodule K V) (hRS : R ≤ S) {b n m : ℕ}
    (hMain : finrank K ↥(S.map R.mkQ ⊓ T.map R.mkQ) ≤ m)
    (hRadial : finrank K ↥(R ⊓ T) ≤ 1)
    (hSize : n + m + 1 ≤ b) :
    n + finrank K ↥(S ⊓ T) ≤ b := by
  rw [fan_radial_contact_rank311 R S T hRS]
  omega

#print axioms fan_radial_contact_rank311
#print axioms fan_radial_low_budget311
end RectangularH3.FortyEight.SmallWide
