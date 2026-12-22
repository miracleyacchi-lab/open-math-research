import X2OrderedRectangularLift0945
import Mathlib.Data.Complex.Basic

namespace RectangularH3.X2

/-- Literal short-branch slope seed and distinct shifts: only original
ordinary q labels move away from the common anchor. Basic and
exceptional star labels stay fixed, so the marked D* kernel from (77)
is not deformed. This is the hSep input for the all-owner slope guard. -/
theorem short_routine_shift1818
    {B Q T : Type*} [Fintype Q]
    (b : B→ℂ) (s : T→ℂ) (anchor : ℂ)
    (hb : Function.Injective b) (hs : Function.Injective s)
    (hba : ∀ j,b j≠anchor) (hsa : ∀ j,s j≠anchor)
    (hbs : ∀ j k,b j≠s k) :
    let slope : B⊕(Q⊕T) → ℂ := Sum.elim b (Sum.elim (fun _ => anchor) s)
    ∃ shift : B⊕(Q⊕T) → ℂ,
      (∀ j, shift (.inl j) = 0) ∧
      (∀ j, shift (.inr (.inr j)) = 0) ∧
      (∀ j, shift (.inr (.inl j)) ≠ 0) ∧
      ∀ i j, i≠j → slope i=slope j → shift i≠shift j := by
  intro slope
  classical
  let e := Fintype.equivFin Q
  let c (j : Q) : ℂ := ((e j).val+1 : ℕ)
  have hc : Function.Injective c := by
    intro i j h
    apply e.injective
    apply Fin.ext
    change (((e i).val + 1 : ℕ):ℂ)=(((e j).val + 1 : ℕ):ℂ) at h
    exact Nat.add_right_cancel (Nat.cast_injective h)
  let shift : B⊕(Q⊕T) → ℂ := Sum.elim (fun _ => 0) (Sum.elim c (fun _ => 0))
  refine ⟨shift,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro j
    change (((e j).val+1 : ℕ) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  · rintro (i|(i|i)) (j|(j|j)) ht he
    · exact False.elim (ht (congrArg Sum.inl (hb he)))
    · exact False.elim (hba i he)
    · exact False.elim (hbs i j he)
    · exact False.elim (hba j he.symm)
    · exact fun h => ht (congrArg (fun q => Sum.inr (Sum.inl q)) (hc h))
    · exact False.elim (hsa j he.symm)
    · exact False.elim (hbs j i he.symm)
    · exact False.elim (hsa i he)
    · exact False.elim (ht (congrArg (fun q => Sum.inr (Sum.inr q)) (hs he)))

#print axioms short_routine_shift1818
end RectangularH3.X2
