import G29Block01Raw

namespace RectangularH3.External.G29

/-- Advance only the state: the array of intermediate coordinates is not needed
    for checking a handful of rows with already known offsets. -/
def pmAdvance : Nat → Nat → Nat
  | 0,s => s
  | n+1,s => pmAdvance n (pmStep s)

theorem pmAdvance_step (n s : Nat) :
    pmAdvance n (pmStep s) = pmStep (pmAdvance n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (pmStep s)

theorem pmAt_add_advance (n j : Nat) :
    pmAt (n+j) = pmAdvance j (pmAt n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,pmAt,ih,← pmAdvance_step]
    rfl

theorem pmAt_advance (n : Nat) : pmAt n = pmAdvance n 1 := by
  simpa only [Nat.zero_add, pmAt] using pmAt_add_advance 0 n

end RectangularH3.External.G29
