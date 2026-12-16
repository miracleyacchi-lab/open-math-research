import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-! The submodule argument in manuscript Lemma 3. It formalizes the
quotient-surjectivity implication, not the tensor-specific computation of
the radial submodule. -/

namespace RectangularH3

variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

theorem full_span_iff_full_image (W S : Submodule K M) (hWS : W ≤ S) :
    S = ⊤ ↔ S.map W.mkQ = ⊤ := by
  constructor
  · intro h
    subst S
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := W.mkQ_surjective y
    exact Submodule.mem_map.mpr ⟨x, Submodule.mem_top, hx⟩
  · intro h
    apply top_unique
    intro x _
    have hxq : W.mkQ x ∈ S.map W.mkQ := by rw [h]; exact Submodule.mem_top
    obtain ⟨u,hu,heq⟩ := Submodule.mem_map.mp hxq
    have hz : W.mkQ (x-u) = 0 := by rw [map_sub,heq,sub_self]
    have hk : x-u ∈ LinearMap.ker W.mkQ := hz
    rw [Submodule.ker_mkQ] at hk
    have hS := S.add_mem (hWS hk) hu
    simpa using hS

#print axioms full_span_iff_full_image

end RectangularH3
