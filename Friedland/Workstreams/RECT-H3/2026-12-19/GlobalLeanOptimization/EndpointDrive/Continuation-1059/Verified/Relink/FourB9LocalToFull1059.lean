import FourB9LocalGale1059

namespace RectangularH3.Four.Multirow
open Nodal Gale
noncomputable section

theorem masked_sum1059 (z : RawFull1059→ℂ) (p : RR1059) (V : BB1059→ℂ) :
    ∑ j, rawY1059 z p j * V j =
    ∑ j : Fin 3,rawY1059 z p (owner1059 p,j) * V (owner1059 p,j) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_single (owner1059 p)
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro j _
    simp [rawY1059,Ne.symm ht]
  · simp

theorem block_ann_of_full1059 (z : RawFull1059→ℂ) (p : RR1059) (t : Fin 3)
    (F : BB1059→Fin 4→ℂ)
    (h : Ann (rawX1059 z) (rawY1059 z) p F) :
    Ann (rawX1059 z) (fun q j=>rawY1059 z q (t,j)) p (fun j i=>F (t,j) i) := by
  refine ⟨?_,?_,?_⟩
  · intro q
    by_cases hq : owner1059 q=t
    · have hh := h.1 q
      rw [masked_sum1059,hq] at hh
      exact hh
    · simp [rawY1059,hq]
  · intro i
    by_cases hp : owner1059 p=t
    · have hh := h.2.1 i
      rw [masked_sum1059,hp] at hh
      exact hh
    · simp [rawY1059,hp]
  · intro j
    exact h.2.2 (t,j)

/-- Three complete physical masked row blocks imply the original full
    4×9 pair test, with no separate raw x-list per receiving block. -/
theorem b9_full_gale1059 :
    ∃ x : RR1059→Fin 4→ℂ, ∃ y : RR1059→BB1059→ℂ,
      GaleDirect id gamma1059 x y := by
  obtain ⟨z,hz⟩ := b9_local_common_raw1059
  refine ⟨rawX1059 z,rawY1059 z,?_⟩
  intro F hF hΓ p
  funext ⟨t,j⟩ i
  have hh := b9_one_block_gale1059 t (rawX1059 z) (fun q j=>rawY1059 z q (t,j)) (hz t)
    (fun p j i=>F p (t,j) i)
    (fun p=>block_ann_of_full1059 z p t (F p) (hF p))
    (fun l j i=>hΓ l (t,j) i) p
  exact congrFun (congrFun hh j) i

#print axioms b9_full_gale1059
end
end RectangularH3.Four.Multirow
