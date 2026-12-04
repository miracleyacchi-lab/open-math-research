import Std

namespace Erdos1052.PrimitiveRecipient

/-- Each target r is assigned its eligible source count and its capacity after lifting costs. -/
def clippedCapacity : List (Nat × Nat) → Nat
  | [] => 0
  | (sources, capacity) :: tail => min sources capacity + clippedCapacity tail

/-- Sum independent recipient bounds, retaining whichever of the two is smaller. -/
theorem sum_allocations (rows : List (Nat × Nat × Nat))
    (fits : ∀ row ∈ rows, row.1 ≤ row.2.1 ∧ row.1 ≤ row.2.2) :
    (rows.map Prod.fst).sum ≤ clippedCapacity (rows.map Prod.snd) := by
  induction rows with
  | nil => simp [clippedCapacity]
  | cons r rest ih =>
      have hd := fits r (by simp)
      have tail := ih (fun row mem => fits row (by simp [mem]))
      have bound : r.1 ≤ min r.2.1 r.2.2 := Nat.le_min.mpr hd
      simpa [clippedCapacity] using Nat.add_le_add bound tail

/-- If the support lies below 4t+1, a target with order 2t is exactly 2t+1. -/
theorem fringe_recipient {q t peak : Nat} (qpos : 1 < q) (le_peak : q ≤ peak)
    (fringe : peak < 4*t+1) (packet : 2*t ∣ q-1) : q = 2*t+1 := by
  obtain ⟨k, hk⟩ := packet
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      have h : 2*t*2 ≤ 2*t*(k+1+1) := Nat.mul_le_mul_left _ (by omega)
      omega

#print axioms sum_allocations
#print axioms fringe_recipient
end Erdos1052.PrimitiveRecipient
