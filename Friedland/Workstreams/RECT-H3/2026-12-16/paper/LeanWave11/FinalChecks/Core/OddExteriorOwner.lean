import FourOwnerOddDelivery

namespace RectangularH3.FourOwner

/-- Numerical room for one additional exterior owner at a low
target. This only provides a new owner index, not a claim that it
extends a selected receiver minor or gives an independent product. -/
theorem reserve_exterior_owner {a : ℕ} (ha : 6≤a)
    (g predecessor h₁ h₂ h₃ : Fin a) :
    ∃ q : Fin a, q≠g ∧ q≠predecessor ∧ q≠h₁ ∧ q≠h₂ ∧ q≠h₃ := by
  classical
  let t : Finset (Fin a) := {g,predecessor,h₁,h₂,h₃}
  have ht : t.card≤5 := by
    dsimp [t]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))))
  have hu : t.card < (Finset.univ : Finset (Fin a)).card := by simp; omega
  obtain ⟨q,_,hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  exact ⟨q,by
    simp only [t,Finset.mem_insert,Finset.mem_singleton,not_or] at hq
    exact hq⟩

#print axioms reserve_exterior_owner
end RectangularH3.FourOwner
