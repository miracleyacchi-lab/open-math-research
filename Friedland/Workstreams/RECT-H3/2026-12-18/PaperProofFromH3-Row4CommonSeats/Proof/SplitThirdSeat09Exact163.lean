import SplitThirdSegments163

namespace RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split159.Pilot
noncomputable section

private def blockDigit0 (b : Fin 38) (u : Fin 16) : ℕ :=
  (thirdBlocks 0)[b.val]! / 64 ^ u.val % 64 % 39

/-- The actual receiver-0 seat 9 has no extra assigned raw marks. The
check touches only one small block at a time and performs no rank math. -/
private theorem exact_block09 (b : Fin 38) : ∀ u : Fin 16,
    blockDigit0 b u=9 ↔ (147≤16*b.val+u.val ∧ 16*b.val+u.val≤158) ∨ 16*b.val+u.val=529 := by
  fin_cases b <;> decide +kernel

theorem receiver0_seat09_exact_occupancy (j : Fin 593) :
    (thirdAssigned 0 j).val=9 ↔ (147≤j.val ∧ j.val≤158) ∨ j.val=529 := by
  let b : Fin 38 := ⟨j.val/16,by have := j.isLt; omega⟩
  let u : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
  have he : 16*b.val+u.val=j.val := by
    change 16*(j.val/16)+j.val%16=j.val
    exact (Nat.mod_add_div j.val 16).trans (by rfl) |> fun t => by omega
  have h := exact_block09 b u
  rw [he] at h
  exact h

#print axioms receiver0_seat09_exact_occupancy
end
end RectangularH3.SmallWide.Split163

