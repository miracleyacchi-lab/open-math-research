import TightReservationPhysical127

/-! Complete the raw reservations from free physical exterior labels.
The code does not import the old padded seat table. -/
namespace RectangularH3.Centered.Tight.Reservation
open Packet Bank SlotMap
noncomputable section

theorem tally_eq (e : ℕ) (xs : List (Option ℕ × ℕ)) :
    CenteredTightReservedRaw.tally e xs = Bank.SlotMap.tally e xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨z,w⟩
    cases z <;> simp [CenteredTightReservedRaw.tally,Bank.SlotMap.tally,ih]

theorem capacity (g : A) (h : CenteredTightReservedRaw.valid g.val = true)
    (k : Fin (bank g).e) : (book g h).load k ≤ (bank g).k := by
  have hh := h
  simp only [CenteredTightReservedRaw.valid, Bool.and_eq_true] at hh
  have hc := hh.1.2
  simp only [CenteredTightReservedRaw.capValid] at hc
  change (∑ j, ((book g h).instructions j k).length) ≤ _
  rw [(book g h).slot_tally,effects g h]
  rw [tally_eq] at hc
  have hk : k.val < (tally
      (bank g).e (CenteredTightReservedRaw.effects g.val)).size := by
    rw [tally_size]
    exact k.isLt
  exact of_decide_eq_true ((Array.all_eq_true.mp hc) _ hk)

theorem label_count (g : A) :
    Fintype.card (Label (bank g)) = CenteredTightReservedRaw.exterior g.val := by
  classical
  unfold Label CenteredTightReservedRaw.exterior
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [←val_finRange,List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  rfl

theorem delivered_count (g : A) (h : CenteredTightReservedRaw.valid g.val = true) :
    (book g h).delivered = CenteredTightReservedRaw.delivered g.val := by
  classical
  unfold CenteredTightReservedRaw.delivered
  rw [←effects g h]
  unfold SlotMap.effects SlotMap.delivered
  rw [Fintype.sum_sigma,List.map_flatMap,SlotMap.fold_slot,
    ←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [List.map_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp [SlotMap.impact,SlotMap.labelRows]

theorem demand (g : A) (h : CenteredTightReservedRaw.valid g.val = true) :
    (bank g).e * (bank g).k - Fintype.card (Label (bank g)) ≤ (book g h).delivered := by
  rw [label_count,delivered_count]
  have hh := h
  simp only [CenteredTightReservedRaw.valid,Bool.and_eq_true] at hh
  exact of_decide_eq_true hh.2

/-- These guards only concern reserved labels, true partial slot
occupancy, and the remaining physical ordinary budget. -/
theorem grid_of_raw_reservations
    (verify : ∀ g : A, CenteredTightReservedRaw.valid g.val = true) :
    GridSpan 25 25 89 (expected 25 25 89) := by
  change GridSpan 25 25 89 407
  exact grid_of_unguarded_paper_budgets bank
    (fun g => book g (verify g))
    (fun g => empty g (verify g))
    (fun g => full g (verify g))
    (fun g => capacity g (verify g))
    (fun g => demand g (verify g))

#print axioms capacity
#print axioms demand
#print axioms grid_of_raw_reservations
end
end RectangularH3.Centered.Tight.Reservation
