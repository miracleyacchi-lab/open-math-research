import X2SameH0Representatives0134
import Mathlib.LinearAlgebra.Dimension.Free

namespace RectangularH3.X1
open Module

abbrev projectedOldSpan0134
    {𝕜 V I : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (H0 : Submodule 𝕜 V) (x : I → V) : Submodule 𝕜 (V ⧸ H0) :=
  Submodule.span 𝕜 (Set.range (H0.mkQ ∘ x))

/-- Complete an underfull selection only with actual original auxiliary slots.
Each supplied physical column map must be onto after the quotient by H0
and the already chosen original columns. No virtual full-space labels. -/
theorem complete_with_actual_unused_slots0134
    {𝕜 V D I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup D] [Module 𝕜 D] [FiniteDimensional 𝕜 V]
    [Fintype I] [Fintype J]
    (H0 : Submodule 𝕜 V) (x : I → V) (aux : J → D →ₗ[𝕜] V)
    (hx : LinearIndependent 𝕜 (H0.mkQ ∘ x))
    (hcount : Fintype.card I + Fintype.card J = finrank 𝕜 (V ⧸ H0))
    (hsurj : ∀ j, Function.Surjective
      ((projectedOldSpan0134 H0 x).mkQ ∘ H0.mkQ ∘ aux j)) :
    ∃ z : J → D, H0 ⊔ (Submodule.span 𝕜 (Set.range x) ⊔
      Submodule.span 𝕜 (Set.range (fun j => aux j (z j)))) = ⊤ := by
  let W := projectedOldSpan0134 H0 x
  have hW : finrank 𝕜 W = Fintype.card I := finrank_span_eq_card hx
  have hAdd := W.finrank_quotient_add_finrank
  have hJ : finrank 𝕜 ((V ⧸ H0) ⧸ W) = Fintype.card J := by omega
  let b : Basis J 𝕜 ((V ⧸ H0) ⧸ W) :=
    (Module.finBasisOfFinrankEq 𝕜 ((V ⧸ H0) ⧸ W) hJ).reindex
      (Fintype.equivFin J).symm
  have hev (j : J) : ∃ d, W.mkQ (H0.mkQ (aux j d)) = b j := hsurj j (b j)
  let z (j : J) : D := Classical.choose (hev j)
  have hz (j : J) : W.mkQ (H0.mkQ (aux j (z j))) = b j :=
    Classical.choose_spec (hev j)
  refine ⟨z,(Submodule.map_mkQ_eq_top H0 _).mp ?_⟩
  rw [Submodule.map_sup,Submodule.map_span,← Set.range_comp]
  change W ⊔ (Submodule.span 𝕜 (Set.range (fun j => aux j (z j)))).map H0.mkQ = ⊤
  apply (Submodule.map_mkQ_eq_top W _).mp
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_span,← Set.range_comp]
  have he : W.mkQ ∘ (H0.mkQ ∘ fun j => aux j (z j)) = b := funext hz
  rw [he]
  exact b.span_eq

end RectangularH3.X1
#print axioms RectangularH3.X1.complete_with_actual_unused_slots0134
