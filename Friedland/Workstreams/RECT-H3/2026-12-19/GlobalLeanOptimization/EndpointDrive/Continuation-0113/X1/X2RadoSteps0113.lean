import X1ActualRankStep0113
import Mathlib.Combinatorics.Hall.Finite

namespace RectangularH3.X1

/-- Actual dimension identity for the quotient used in the vector Rado
induction (not ordinary set Hall). -/
theorem quotient_rank_add_base0113 {𝕜 V : Type*}
    [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (A W : Submodule 𝕜 V) :
    Module.finrank 𝕜 (A.map W.mkQ) + Module.finrank 𝕜 W =
      Module.finrank 𝕜 ↑(A ⊔ W : Submodule 𝕜 V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (W.mkQ.comp A.subtype)
  have hk : (LinearMap.ker (W.mkQ.comp A.subtype)).map A.subtype = A ⊓ W := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_comm]
  have hker : Module.finrank 𝕜 (LinearMap.ker (W.mkQ.comp A.subtype)) =
      Module.finrank 𝕜 ↑(A ⊓ W : Submodule 𝕜 V) := by
    rw [← hk, Submodule.finrank_map_subtype_eq]
  rw [LinearMap.range_comp, Submodule.range_subtype, hker] at h
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A W
  omega

/-- In the tight-set branch, its exact dimension is removed; in the slack
branch, use a base of dimension one and the extra unit of budget. -/
theorem quotient_hall_step0113 {𝕜 V : Type*}
    [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (A W : Submodule 𝕜 V) (n : ℕ)
    (h : n + Module.finrank 𝕜 W ≤ Module.finrank 𝕜 ↑(A ⊔ W : Submodule 𝕜 V)) :
    n ≤ Module.finrank 𝕜 (A.map W.mkQ) := by
  rw [← quotient_rank_add_base0113 A W] at h
  omega

/-- Coordinate Hall is available as a distinct-representative special
case. It does not prove the arbitrary-subspace representative theorem. -/
theorem coordinate_hall0113 {I J : Type*} [Finite I] [DecidableEq J]
    (t : I → Finset J) (h : ∀ s : Finset I, s.card ≤ (s.biUnion t).card) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, f i ∈ t i :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h

end RectangularH3.X1
#print axioms RectangularH3.X1.quotient_rank_add_base0113
#print axioms RectangularH3.X1.quotient_hall_step0113
#print axioms RectangularH3.X1.coordinate_hall0113
