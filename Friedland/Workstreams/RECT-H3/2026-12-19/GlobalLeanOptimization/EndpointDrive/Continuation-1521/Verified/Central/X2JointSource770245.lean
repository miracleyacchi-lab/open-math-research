import X2JointFrameAvoidance0245
import Mathlib.Tactic.FinCases

namespace RectangularH3.X2
open Submodule LinearMap Module

variable {k E V : Type*} [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
variable [AddCommGroup V] [Module k V]

private theorem finrank_projected_add_intersection_0245
    (P : E →ₗ[k] V) (W : Submodule k E) :
    finrank k (W.map P) + finrank k (W ⊓ LinearMap.ker P : Submodule k E) = finrank k W := by
  let f := P.comp W.subtype
  let K : Submodule k W := LinearMap.ker f
  have hR : LinearMap.range f = W.map P := by
    rw [LinearMap.range_comp,range_subtype]
  let g : K →ₗ[k] E := W.subtype.comp K.subtype
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hK : LinearMap.range g = W ⊓ LinearMap.ker P := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨(y:W).2,y.2⟩
    · intro hx
      exact ⟨⟨⟨x,hx.1⟩,hx.2⟩,rfl⟩
  have hdim : finrank k (W ⊓ LinearMap.ker P : Submodule k E) = finrank k K := by
    rw [← hK,LinearMap.finrank_range_of_inj hg]
  rw [hdim, ←hR]
  exact f.finrank_range_add_finrank_ker

/-- The single inverse-image kernel of the outgoing receiver in (77).
It kills exactly D*W′ inside D*W, not the leftover r columns. -/
theorem select_outgoing_kernel_77_0245 [Infinite k]
    (W W₀ Wstar S : Submodule k E) (m : ℕ)
    (hS : S ≤ Wstar) (hW : Disjoint S W) (h0 : Disjoint S W₀)
    (hWL : finrank k W + m ≤ finrank k E)
    (h0L : finrank k W₀ + m ≤ finrank k E)
    (hstarL : finrank k Wstar + m ≤ finrank k E)
    (hm : finrank k S ≤ m) :
    ∃ N : Submodule k E,
      finrank k N = m ∧ S ≤ N ∧ Disjoint N W ∧
        N ⊓ W₀ = ⊥ ∧ N ⊓ Wstar = S := by
  classical
  let F : Fin 3 → Submodule k E := ![W,W₀,Wstar]
  have h : ∀ i, finrank k ↥(S ⊔ F i) + (m-finrank k S) ≤ finrank k E := by
    intro i
    fin_cases i
    · change finrank k ↥(S ⊔ W) + (m-finrank k S) ≤ _
      have := Submodule.finrank_add_le_finrank_add_finrank S W
      omega
    · change finrank k ↥(S ⊔ W₀) + (m-finrank k S) ≤ _
      have := Submodule.finrank_add_le_finrank_add_finrank S W₀
      omega
    · change finrank k ↥(S ⊔ Wstar) + (m-finrank k S) ≤ _
      rw [sup_of_le_right hS]
      omega
  obtain ⟨N,hSN,hDim,hN⟩ := extend_prescribed_intersections_0245 S F (m-finrank k S) h
  obtain ⟨h1,h2,h3⟩ : N ⊓ W = S ⊓ W ∧ N ⊓ W₀ = S ⊓ W₀ ∧
      N ⊓ Wstar = S ⊓ Wstar := ⟨hN 0,hN 1,hN 2⟩
  refine ⟨N,by omega,hSN,disjoint_iff.mpr (h1.trans hW.eq_bot),
    h2.trans h0.eq_bot,h3.trans (inf_of_le_left hS)⟩

/-- Reading the kernel against the same actual projection gives both
(77) ranks. No caller-supplied rank hypothesis survives. -/
theorem actual_77_rank_from_fixed_kernel_0245
    (YB : E →ₗ[k] V) (N W₀ Wstar S : Submodule k E)
    (hKer : LinearMap.ker YB = N)
    (hN0 : N ⊓ W₀ = ⊥) (hNstar : N ⊓ Wstar = S) :
    finrank k (W₀.map YB) = finrank k W₀ ∧
      finrank k (Wstar.map YB) = finrank k Wstar - finrank k S := by
  have h0 := finrank_projected_add_intersection_0245 YB W₀
  have hs := finrank_projected_add_intersection_0245 YB Wstar
  rw [hKer,inf_comm W₀ N,hN0,finrank_bot,add_zero] at h0
  rw [hKer,inf_comm Wstar N,hNstar] at hs
  exact ⟨h0,by omega⟩

end RectangularH3.X2
#print axioms RectangularH3.X2.select_outgoing_kernel_77_0245
#print axioms RectangularH3.X2.actual_77_rank_from_fixed_kernel_0245
