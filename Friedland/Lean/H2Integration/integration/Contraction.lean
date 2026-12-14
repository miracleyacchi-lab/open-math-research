import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! Unbalanced-chain §3. The two rank inputs concern the same point in
parameter space. This proves the linear algebra after choosing that point. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryPencil
open LinearMap Module
variable {F E Y Z : Type} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

omit [FiniteDimensional F E] in
theorem kernel_on (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) :
    finrank F (ker (C.domRestrict (ker A))) = finrank F (ker A ⊓ ker C : Submodule F E) := by
  have he : (ker (C.domRestrict (ker A))).map (ker A).subtype =
      (ker A ⊓ ker C : Submodule F E) := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    · rintro ⟨hv,hc⟩
      exact ⟨⟨v,hv⟩,hc,rfl⟩
  rw [← he,Submodule.finrank_map_subtype_eq]

theorem rank_pair (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) :
    finrank F (range (A.prod C)) =
      finrank F (range A) + finrank F (range (C.domRestrict (ker A))) := by
  have h := finrank_range_add_finrank_ker (A.prod C)
  have ha := finrank_range_add_finrank_ker A
  have hc := finrank_range_add_finrank_ker (C.domRestrict (ker A))
  rw [ker_prod] at h
  rw [kernel_on] at hc
  omega

/-- In the odd case, restriction to cX=0 measures exactly the kernel
lost by the middle equations. Both dimension assumptions are explicit. -/
theorem contraction (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) (κ N : ℕ)
    (ha : finrank F (ker A)=κ)
    (he : finrank F (ker (A.domRestrict (ker C)))=κ-N) :
    finrank F (range (C.domRestrict (ker A))) = min κ N := by
  have hc := finrank_range_add_finrank_ker (C.domRestrict (ker A))
  rw [kernel_on,inf_comm] at he
  rw [kernel_on] at hc
  omega

theorem gain (A : E →ₗ[F] Y) (C : E →ₗ[F] Z) (w : ℕ)
    (he : finrank F (ker (A.domRestrict (ker C)))=finrank F (ker A)-w) :
    finrank F (range (A.prod C)) = min (finrank F E) (finrank F (range A)+w) := by
  rw [rank_pair,contraction A C _ w rfl he]
  have ha := finrank_range_add_finrank_ker A
  omega
#print axioms rank_pair
#print axioms contraction
#print axioms gain
end ResearchVerification.Friedland.RectH2.SecondaryPencil
