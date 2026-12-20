import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace RectangularH3.SharedSpine
open Module LinearMap
set_option maxHeartbeats 500000 in
/-- The own-batch ordinary arms in FULL_MULTIBATCH §3(5) are the genuine
coordinates of H/N, so their common zero set is exactly N. -/
theorem scalar_own_normal_cutoff_coordinates
    {K V I : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype I]
    (H N : Submodule K V)
    (h : finrank K (H ⧸ N.comap H.subtype) = Fintype.card I) :
    ∃ g : I → Dual K H, LinearIndependent K g ∧
      ∀ x : H, (∀ i, g i x = 0) ↔ x.val ∈ N := by
  classical
  let W := N.comap H.subtype
  let b : Basis I K (H ⧸ W) := (finBasisOfFinrankEq K (H ⧸ W) h).reindex (Fintype.equivFin I).symm
  let g := fun i => (b.dualBasis i).comp W.mkQ
  have hD : Function.Injective W.mkQ.dualMap :=
    LinearMap.dualMap_injective_of_surjective W.mkQ_surjective
  refine ⟨g, ?_, fun x => ?_⟩
  · change LinearIndependent K (fun i => W.mkQ.dualMap (b.dualBasis i))
    exact b.dualBasis.linearIndependent.map' W.mkQ.dualMap (LinearMap.ker_eq_bot.mpr hD)
  · change (∀ i, (b.dualBasis i) (W.mkQ x) = 0) ↔ x ∈ W
    rw [← Submodule.Quotient.mk_eq_zero W]
    constructor
    · intro hg
      apply b.repr.injective
      ext i
      simpa using hg i
    · intro hx
      simp [hx]
#print axioms scalar_own_normal_cutoff_coordinates
end RectangularH3.SharedSpine
