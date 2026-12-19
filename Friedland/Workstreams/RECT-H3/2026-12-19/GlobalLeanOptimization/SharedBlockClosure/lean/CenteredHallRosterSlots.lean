import CenteredHallRosterBridge

namespace RectangularH3.Centered

/-- Two scalar inequalities at each roster index suffice for a proposed
integer shift. There is no need to enumerate cyclic cuts or edge counts. -/
def hallRosterShiftCheck {n : ℕ} (hn : 0<n) (S D : Fin n→ℕ) (w : ℕ) (k : ℤ) : Bool :=
  let Q := rosterHallTotal hn S
  let s := hallLift n hn (rosterHallPrefix hn S) Q
  let d := hallLift n hn (rosterHallPrefix hn D) Q
  decide (∀ j : Fin n, s j.val≤d ((j.val:ℤ)+w)+k ∧ d j.val+k≤s j.val)

/-- This is the assignment between the original, pre-existing slot counts.
A single edge multiplicity is used by the sender and receiver. -/
theorem hall_roster_slots_of_shift_check {n : ℕ} (hn : 0<n) (S D : Fin n→ℕ)
    (heq : rosterHallTotal hn D = rosterHallTotal hn S) (w : ℕ) (k : ℤ)
    (ok : hallRosterShiftCheck hn S D w k=true) :
    let Q := rosterHallTotal hn S
    let edge := finiteHallEdge n hn (rosterHallPrefix hn S) (rosterHallPrefix hn D) Q k
    ∀ (j : Fin n) (i : ℤ),
      Nonempty (Fin (S j) ≃ (Σ d : Fin (w+1), Fin (edge j d.val).toNat)) ∧
      Nonempty (Fin (D (hallResidue n hn (i+w))) ≃
        (Σ d : Fin (w+1),
          Fin (edge (hallResidue n hn (i+d.val)) (w-d.val)).toNat)) := by
  dsimp only
  intro j i
  have h := of_decide_eq_true ok
  refine finiteHall_slot_partitions n hn _ _ _ k w (rosterHallLift_monotone hn S)
    (heq ▸ rosterHallLift_monotone hn D) (fun g => (h g).1) (fun g => (h g).2)
    i j _ _ ?_ ?_
  · rw [rosterHallLift_succ, hallResidue_coe_fin hn j]
  · conv_lhs => rw [← heq]
    exact rosterHallLift_succ hn D (i+w)

#print axioms hall_roster_slots_of_shift_check
end RectangularH3.Centered
