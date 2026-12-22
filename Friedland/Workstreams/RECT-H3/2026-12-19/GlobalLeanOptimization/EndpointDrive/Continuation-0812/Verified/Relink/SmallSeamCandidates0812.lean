import PencilWideGate
namespace RectangularH3.Backwards107
/-- The already accepted seam width and parity reduce the first-axis part
to two short lists after the original diagonal Pencil certificates and
noncyclic 7,9,14 are removed. This is a narrowing of candidates, not a
claim that every listed point belongs to the current Scope. -/
theorem small_seam_candidates0812 {h m : ℕ}
    (hh : 3≤h) (ha : 2*h+1≤12) (hm : h≤m) (hw : m+1<h*(h-1))
    (hn : ¬ShortPencil.Wide.Certified (2*h+1) (2*m+1) (2*m+2*h))
    (h7914 : ¬(2*h+1=7 ∧ 2*m+1=9 ∧ 2*m+2*h=14)) :
    (h=4 ∧ 5≤m ∧ m≤10) ∨ (h=5 ∧ 6≤m ∧ m≤18) := by
  rcases (show h=3 ∨ h=4 ∨ h=5 by omega) with h3|h4|h5
  · subst h
    rcases (show m=3 ∨ m=4 by omega) with h3|h4
    · subst m
      exact False.elim (hn (by decide +kernel))
    · subst m
      exact False.elim (h7914 (by decide))
  · subst h
    have h5 : m≠4 := by
      intro he
      subst m
      exact hn (by decide +kernel)
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · subst h
    have h6 : m≠5 := by
      intro he
      subst m
      exact hn (by decide +kernel)
    exact Or.inr ⟨rfl,by omega,by omega⟩

#print axioms small_seam_candidates0812
end RectangularH3.Backwards107
