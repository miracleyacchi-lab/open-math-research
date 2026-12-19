import CoreFanLowRadialBudget311
import CoreFanCoflag285

/-! The low-width inequality must use the restriction to the actual
marked tangent after the radial quotient. This lemma identifies that
width with the codimension of the actual contact intersection. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem fan_contact_intersection_of_width315 (S T : Submodule K V) :
    finrank K (range (S.mkQ.comp T.subtype)) + finrank K ↥(S ⊓ T) =
      finrank K T := by
  let f := S.mkQ.comp T.subtype
  have he : ker f = (S ⊓ T).comap T.subtype := by
    ext x
    have hx : (x : V) ∈ T := x.property
    simp only [f,LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.comap_inf,
      Submodule.mem_inf,Submodule.mem_comap,Submodule.subtype_apply,hx,and_true]
  have hk : finrank K (ker f) = finrank K ↥(S ⊓ T) := by
    rw [he]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  simpa only [hk,f] using f.finrank_range_add_finrank_ker

theorem fan_low_contact_width315
    (R S T : Submodule K V) {ell w b k : ℕ}
    (hT : finrank K (T.map R.mkQ) = ell)
    (hw : finrank K (range ((S.map R.mkQ).mkQ.comp (T.map R.mkQ).subtype)) = w)
    (hLow : ell-w ≤ b-k) (hk : 0<k) (hkb : k≤b) :
    (k-1) + finrank K ↥(S.map R.mkQ ⊓ T.map R.mkQ) + 1 ≤ b := by
  have h := fan_contact_intersection_of_width315 (S.map R.mkQ) (T.map R.mkQ)
  rw [hw,hT] at h
  omega

#print axioms fan_contact_intersection_of_width315
#print axioms fan_low_contact_width315
end RectangularH3.FortyEight.SmallWide
