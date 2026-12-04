import Std

namespace Erdos1052.GroupedTransfer

/-- A batch of n equal valuations of height w multiplies the bound on the
    accumulated budget by at most 1+n*Q. -/
theorem batch (B n w Q : Nat) (hw : w ≤ Q*B) :
    B+n*w ≤ (1+n*Q)*B := by
  have h := Nat.mul_le_mul_left n hw
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left h B

def ceiling (Q : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (n,_) :: tail => (1+n*Q)*ceiling Q tail

def total : List (Nat × Nat) → Nat
  | [] => 0
  | (n,w) :: tail => n*w+total tail

def valid (Q B : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (n,w) :: tail => w ≤ Q*B ∧ valid Q (B+n*w) tail

theorem groupedCeiling (Q : Nat) (rows : List (Nat × Nat)) (B : Nat)
    (input : valid Q B rows) : B+total rows ≤ B*ceiling Q rows := by
  induction rows generalizing B with
  | nil => simp [total,ceiling]
  | cons row tail ih =>
    obtain ⟨n,w⟩ := row
    obtain ⟨first,rest⟩ := input
    simp only [total,ceiling]
    calc
      B+(n*w+total tail) = (B+n*w)+total tail := (Nat.add_assoc _ _ _).symm
      _ ≤ (B+n*w)*ceiling Q tail := ih _ rest
      _ ≤ ((1+n*Q)*B)*ceiling Q tail := Nat.mul_le_mul_right _ (batch _ _ _ _ first)
      _ = B*((1+n*Q)*ceiling Q tail) := by ac_rfl

#print axioms groupedCeiling
end Erdos1052.GroupedTransfer
