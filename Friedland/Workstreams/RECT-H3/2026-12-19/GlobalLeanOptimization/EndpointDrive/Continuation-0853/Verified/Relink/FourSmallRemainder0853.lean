import Five1014CutP360812
namespace RectangularH3.Backwards107

/-- The accepted remainder cut excludes these apparent small interior
candidates. Only the old integer criterion is tested. -/
theorem four_small_remainder_not_live0853 {b c : ℕ}
    (h : (b,c)=(8,14) ∨ (b,c)=(10,20) ∨ (b,c)=(11,20)) :
    ¬scopeAfterFive10140812 4 b c := by
  intro hp
  have h36 : scopeAfterSeven77170711 4 b c := hp.1
  have hn : ¬remainderActualHit2258 4 b c := h36.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.2
  apply hn
  rcases h with h|h|h <;> simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl,rfl⟩ <;> unfold remainderActualHit2258 <;> decide +kernel

#print axioms four_small_remainder_not_live0853
end RectangularH3.Backwards107
