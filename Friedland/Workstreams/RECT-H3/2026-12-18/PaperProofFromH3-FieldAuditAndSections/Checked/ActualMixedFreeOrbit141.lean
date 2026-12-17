import ActualOutsideMixedBumpMem139

namespace RectangularH3.FortyEight.Mixed
open MvPolynomial
variable {r a b c : ℕ}

theorem free_marks_open141 (j : Fin a) :
    Contact.Generic (fun z : Marks r a b c → ℂ =>
      ∀ g : Equiv.Perm (Fin r), g ≠ 1 → z ∘ markAction a b c g ≠ z) := by
  classical
  have h (g : Equiv.Perm (Fin r)) :
      Contact.Generic (fun z : Marks r a b c → ℂ =>
        g ≠ 1 → z ∘ markAction a b c g ≠ z) := by
    by_cases hg : g = 1
    · exact ⟨1,one_ne_zero,fun z _ h => (h hg).elim⟩
    have hi : ∃ i : Fin r, g i ≠ i := by
      by_contra! h
      exact hg (Equiv.ext h)
    obtain ⟨i,hi⟩ := hi
    let p : MvPolynomial (Marks r a b c) ℂ :=
      X (.inl (g i,.inl j)) - X (.inl (i,.inl j))
    have hp : p ≠ 0 := by
      intro h
      apply hi
      have e := X_injective (sub_eq_zero.mp h)
      simpa using congrArg (fun q : Marks r a b c => Sum.elim Prod.fst Prod.fst q) e
    refine ⟨p,hp,fun z hz _ he => hz ?_⟩
    have e := congrFun he (.inl (i,.inl j))
    change z (.inl (g i,.inl j)) = z (.inl (i,.inl j)) at e
    simp [p,e]
  exact Contact.generic_forall h

#print axioms free_marks_open141
end RectangularH3.FortyEight.Mixed
