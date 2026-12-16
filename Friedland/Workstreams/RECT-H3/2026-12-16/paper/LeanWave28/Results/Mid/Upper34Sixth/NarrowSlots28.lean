import NarrowRoster28
import Narrow27Q0
import Narrow27B0

/-! Close 45 of the 48 residual keys by direct constructor proofs.
All claims are kernel reductions or ordinary list reasoning. -/
namespace RectangularH3.SplitBatch27.Narrow
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def todo3 (z : Nat) : Prop :=
  z = 19 + 32*19 + 4096*188 ∨
  z = 21 + 32*21 + 4096*231 ∨
  z = 21 + 32*21 + 4096*235

instance (z : Nat) : Decidable (todo3 z) := by unfold todo3; infer_instance

def ready (z : Nat) : Bool := decide (z ∈ Narrow27Q0Keys ∨ z ∈ Narrow27B0Keys ∨ todo3 z)

theorem checked_ready {a : Nat} (ha : 19 ≤ a) (ha' : a ≤ 24) :
    (todo28 a).all ready = true := by
  have H : a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl <;> kernel_bool_refl

theorem ready_slots {a z : Nat} (ha : 19 ≤ a) (ha' : a ≤ 24) (hz : z ∈ todo28 a) :
    Routed z ∨ todo3 z := by
  have h : ready z = true := List.all_eq_true.mp (checked_ready ha ha') z hz
  unfold ready at h
  rcases of_decide_eq_true h with h|h|h
  · exact Or.inl (Narrow27Q0Proof.one h)
  · exact Or.inl (Narrow27B0Proof.one h)
  exact Or.inr h

#print axioms checked_ready
#print axioms ready_slots
end RectangularH3.SplitBatch27.Narrow
