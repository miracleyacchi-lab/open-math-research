import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Same physical cyclic construction as the accepted general pure transport,
but a single actual weight class avoids the unnecessary m≥348 quota bound. -/
theorem centered_32_50_90_pure_quota_grid1858 : GridSpan 32 50 90 848 := by
  let M : Fin 32 → ℕ := fun i => if i.val % 2 = 0 then 26 else 27
  let d : Fin 32 → Unit := fun _ => ()
  let Q : Unit → Fin 32 → ℕ := fun _ i => if i.val % 2 = 0 then 32 else 21
  let n : Unit → ℕ := fun _ => 32
  let w : Unit → ℕ := fun _ => 3
  let Smax : Unit → ℕ := fun _ => 27
  let Qmax : Unit → ℕ := fun _ => 32
  let cls : ∀ j, Fin (n j) ≃ {i : Fin 32 // d i = j} := fun j =>
    { toFun := fun i => ⟨i, by cases j; rfl⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  apply grid_of_pure_numeric_transport102 (J := Unit) (by decide : 8 ≤ 32)
    M ?_ d Q n w Smax Qmax cls <;> decide +kernel

#print axioms centered_32_50_90_pure_quota_grid1858
end RectangularH3.EarlyTransport46
