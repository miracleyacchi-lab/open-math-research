import Contraction
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
namespace ResearchVerification.Friedland.RectH2.SecondaryPencil
open LinearMap Module
variable {F E Y Z : Type} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
  (H : Type) [AddCommGroup H] [Module F H] [FiniteDimensional F H]

/-- Choose the short output coefficients on the actual range of the
contraction, extending them arbitrarily outside that range. -/
theorem postselect (C : E →ₗ[F] Z) :
    ∃ D : Z →ₗ[F] H, finrank F (range (D.comp C)) =
      min (finrank F (range C)) (finrank F H) := by
  rcases le_total (finrank F (range C)) (finrank F H) with h|h
  · obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
    obtain ⟨D,hd⟩ := f.exists_extend
    have hr : range (D.comp C) = range f := by
      rw [← hd,range_comp,range_comp,(range C).range_subtype]
    exact ⟨D,by rw [hr,finrank_range_of_inj hf,min_eq_left h]⟩
  · obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
    let e := (range C).subtype.comp f
    obtain ⟨D,hd⟩ := e.exists_leftInverse_of_injective
      (ker_eq_bot.mpr ((range C).subtype_injective.comp hf))
    have hs : Function.Surjective (D.comp C) := by
      intro y
      obtain ⟨v,hv⟩ := (f y).property
      refine ⟨v,?_⟩
      rw [comp_apply,hv]
      exact DFunLike.congr_fun hd y
    refine ⟨D,?_⟩
    rw [range_eq_top.mpr hs,finrank_top,min_eq_right h]

/-- §3's odd middle row. The two input ranks are simultaneous. The
output D is a single linear map on the unrestricted ambient space. -/
theorem middle_choice (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) (κ N : ℕ)
    (ha : finrank F (ker A)=κ)
    (he : finrank F (ker (A.domRestrict (ker C)))=κ-N)
    (hw : finrank F H ≤ N) :
    ∃ D : Z →ₗ[F] H, finrank F (range (A.prod (D.comp C))) =
      min (finrank F E) (finrank F (range A)+finrank F H) := by
  obtain ⟨D,hd⟩ := postselect H (C.domRestrict (ker A))
  have h := finrank_range_add_finrank_ker A
  rw [contraction A C κ N ha he] at hd
  refine ⟨D,?_⟩
  rw [rank_pair]
  change finrank F (range A) + finrank F (range (D.comp (C.domRestrict (ker A)))) = _
  rw [hd]
  omega
#print axioms postselect
#print axioms middle_choice
end ResearchVerification.Friedland.RectH2.SecondaryPencil
