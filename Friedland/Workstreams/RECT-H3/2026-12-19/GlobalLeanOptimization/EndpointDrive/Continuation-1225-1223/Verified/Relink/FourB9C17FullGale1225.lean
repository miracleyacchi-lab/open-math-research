import FourB9C17BlockGale1225
namespace RectangularH3.Four.Multirow
open Nodal Gale
noncomputable section
open scoped BigOperators

theorem masked_sum17 (z : RawF17→ℂ) (p : RR17) (V : BB17→ℂ) :
    ∑ j,rawY17 z p j*V j =
      ∑ j : Fin 3, rawY17 z p (owner17 p,j)*V (owner17 p,j) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_single (owner17 p)
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro j _
    simp [rawY17,Ne.symm ht]
  · simp

theorem block_ann_full17 (z : RawF17→ℂ) (p : RR17) (t : Fin 3)
    (F : BB17→Fin 4→ℂ) (h : Ann (rawX17 z) (rawY17 z) p F) :
    Ann (rawX17 z) (fun q j=>rawY17 z q (t,j)) p (fun j i=>F (t,j) i) := by
  refine ⟨?_,?_,?_⟩
  · intro q
    by_cases hq : owner17 q=t
    · have hh := h.1 q
      rw [masked_sum17,hq] at hh
      exact hh
    · simp [rawY17,hq]
  · intro i
    by_cases hp : owner17 p=t
    · have hh := h.2.1 i
      rw [masked_sum17,hp] at hh
      exact hh
    · simp [rawY17,hp]
  · intro j
    exact h.2.2 (t,j)

theorem full_base_extra_gale17 :
    ∃ x : RR17→Fin 4→ℂ,∃ y : RR17→BB17→ℂ,
      GaleDirect base17 gammaBase17 x y ∧
      GaleDirect extra17 (fun (_ : Fin 1) (_ : VV17)=>1) x y := by
  obtain ⟨z,hz⟩:=local_common_raw17
  refine ⟨rawX17 z,rawY17 z,?_,?_⟩
  · intro F hF hΓ p
    funext ⟨t,j⟩ i
    have HH := base_block_gale17 t (rawX17 z) (fun q j=>rawY17 z q (t,j)) (hz t)
      (fun p j i=>F p (t,j) i)
      (fun p=>block_ann_full17 z (base17 p) t (F p) (hF p))
      (fun l j i=>hΓ l (t,j) i) p
    exact congrFun (congrFun HH j) i
  · intro F hF hΓ p
    funext ⟨t,j⟩ i
    have HH := extra_block_gale17 t (rawX17 z) (fun q j=>rawY17 z q (t,j)) (hz t)
      (fun p j i=>F p (t,j) i)
      (fun p=>block_ann_full17 z (extra17 p) t (F p) (hF p))
      (fun l j i=>hΓ l (t,j) i) p
    exact congrFun (congrFun HH j) i

#print axioms full_base_extra_gale17
end
end RectangularH3.Four.Multirow
