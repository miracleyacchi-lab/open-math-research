import SplitNestedThird164

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split163
open Matrix
noncomputable section

abbrev Owner13Index (u : Fin 6) := (Fin (u.val+1) ⊕ Fin (14-u.val)) ⊕ Fin 12
abbrev Owner12Index (v : Fin 3) := (Fin (1+v.val) ⊕ Fin (6-v.val)) ⊕ (Fin 5 ⊕ Fin 15)

/-- Reindex the exact owner-13 order, removing the empty successor slot. -/
def owner13Ticket (u : Fin 6) : Owner13Index u ≃ Ticket (.inl u) :=
  Equiv.sumCongr (Equiv.sumEmpty (Repair (.inl u)) (Fin 0)).symm (Equiv.refl (Fin 12))

/-- Reindex the exact owner-12 order with completions first in the
secondary branch. The single natural-number cast is 1+v = v+1. -/
def owner12Ticket (v : Fin 3) : Owner12Index v ≃ Ticket (.inr v) :=
  let A : (Fin (1+v.val) ⊕ Fin (6-v.val)) ≃ Repair (.inr v) :=
    Equiv.sumCongr (finCongr (Nat.add_comm 1 v.val)) (Equiv.refl _)
  (Equiv.sumCongr A (Equiv.sumComm (Fin 5) (Fin 15))).trans
    (Equiv.sumAssoc (Repair (.inr v)) (Fin 15) (Fin 5)).symm

theorem owner13_third_readback (u : Fin 6) (j : Owner13Index u) :
    ticketThird (.inl u) (owner13Ticket u j) =
      Sum.elim (fun _ : Repair (.inl u) => combEval (.inl u)) (completionMark (.inl u)) j := by
  cases j <;> rfl

theorem owner12_third_readback (v : Fin 3) (j : Owner12Index v) :
    ticketThird (.inr v) (owner12Ticket v j) =
      Sum.elim (fun _ : Fin (1+v.val) ⊕ Fin (6-v.val) => combEval (.inr v))
        (Sum.elim (completionMark (.inr v)) (successorEval (.inr v))) j := by
  rcases j with _|(_|_) <;> rfl

/-- Both current middle certificate APIs can now use the same full
receiver-0 segmented third tuple, without changing their index orders. -/
theorem nested_reindexed_third_source
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 0,vecMul (z t.val) G=axis (thirdAssigned 0 t.val)) :
    (∀ (u : Fin 6) (j : Owner13Index u),
      vecMul (z (Sum.elim (fun _ : Repair (.inl u) => combEval (.inl u))
        (completionMark (.inl u)) j)) G=axis (nestedSlot (.inl u))) ∧
    (∀ (v : Fin 3) (j : Owner12Index v),
      vecMul (z (Sum.elim (fun _ : Fin (1+v.val) ⊕ Fin (6-v.val) => combEval (.inr v))
        (Sum.elim (completionMark (.inr v)) (successorEval (.inr v))) j)) G=axis (nestedSlot (.inr v))) := by
  constructor
  · intro u j
    rw [← owner13_third_readback]
    exact nested_ticket_third_source z G hfull (.inl u) (owner13Ticket u j)
  · intro v j
    rw [← owner12_third_readback]
    exact nested_ticket_third_source z G hfull (.inr v) (owner12Ticket v j)

#print axioms owner13_third_readback
#print axioms owner12_third_readback
#print axioms nested_reindexed_third_source
end
end RectangularH3.SmallWide.Split164

