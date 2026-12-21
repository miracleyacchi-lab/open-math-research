import SharedSpineFixedPAdmissibleCenterRelink1159

namespace RectangularH3.SharedSpine
open Matrix
variable {K V D I J : Type*} [Field K] [Fintype V] [DecidableEq V]
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Translate the original companion's Fin row list to the literal batch labels,
without changing its actual P, A, or the projected-annihilator condition. -/
theorem fixedP_directness_reindex
    (P : Matrix D V K) (l : J → K) (A : Matrix V V K)
    (e : I ≃ J) (h : Function.Injective (fixedPDirectnessMatrix P l A).mulVec) :
    Function.Injective (fixedPDirectnessMatrix P (l ∘ e) A).mulVec := by
  rw [fixedPDirectnessMatrix_injective_iff] at h ⊢
  intro n hn hs
  let m : J → (V ⊕ D) → K := n ∘ e.symm
  have hm (j : J) : (fixedPBatchPencil P (l j) A)ᵀ *ᵥ m j = 0 := by
    simpa only [m, Function.comp_apply, e.apply_symm_apply] using hn (e.symm j)
  have hsum (v : V) : ∑ j, m j (.inl v) = 0 := by
    calc
      _ = ∑ i, n i (.inl v) := (Fintype.sum_equiv e _ _ (fun i => by simp [m])).symm
      _ = 0 := hs v
  have hm0 := h m hm hsum
  funext i v
  simpa only [m, Function.comp_apply, e.symm_apply_apply, Pi.zero_apply] using
    congrFun (congrFun hm0 (e i)) v

#print axioms fixedP_directness_reindex
end RectangularH3.SharedSpine
