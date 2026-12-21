import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RectangularH3.X1

/-- Gluing step in the actual vector Rado induction. Quotient representatives
are lifted in their own original subspaces, and the existing left witnesses
are unchanged. -/
theorem lift_and_append_quotient_representatives0113
    {𝕜 V I J : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (A : I → Submodule 𝕜 V) (B : J → Submodule 𝕜 V) (v : I → V)
    (hv : LinearIndependent 𝕜 v) (hm : ∀ i, v i ∈ A i)
    (w : J → V ⧸ Submodule.span 𝕜 (Set.range v))
    (hw : LinearIndependent 𝕜 w)
    (hwB : ∀ j, w j ∈ (B j).map (Submodule.span 𝕜 (Set.range v)).mkQ) :
    ∃ z : I ⊕ J → V, LinearIndependent 𝕜 z ∧
      (∀ i, z (.inl i) = v i ∧ z (.inl i) ∈ A i) ∧
      ∀ j, z (.inr j) ∈ B j := by
  let W := Submodule.span 𝕜 (Set.range v)
  have hl (j : J) : ∃ u : V, u ∈ B j ∧ W.mkQ u = w j :=
    Submodule.mem_map.mp (hwB j)
  let u (j : J) : V := Classical.choose (hl j)
  have hu (j : J) : u j ∈ B j := (Classical.choose_spec (hl j)).1
  have hq (j : J) : W.mkQ (u j) = w j := (Classical.choose_spec (hl j)).2
  have he : W.mkQ ∘ u = w := funext hq
  have hcomp : LinearIndependent 𝕜 (W.mkQ ∘ u) := by rw [he]; exact hw
  have hdi := Submodule.range_ker_disjoint hcomp
  rw [Submodule.ker_mkQ] at hdi
  exact ⟨Sum.elim v u, hv.sum_type (LinearIndependent.of_comp W.mkQ hcomp) hdi.symm,
    fun i => ⟨rfl,hm i⟩, hu⟩

end RectangularH3.X1
#print axioms RectangularH3.X1.lift_and_append_quotient_representatives0113
