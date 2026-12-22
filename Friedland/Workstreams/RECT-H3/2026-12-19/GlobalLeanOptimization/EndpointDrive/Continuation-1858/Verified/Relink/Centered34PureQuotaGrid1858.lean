import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Same physical cyclic construction as the accepted general pure transport,
but a single actual weight class avoids the unnecessary m≥348 quota bound. -/
theorem centered_34_50_100_pure_quota_grid1858 : GridSpan 34 50 100 935 := by
  let M : Fin 34 → ℕ := fun i => if i.val % 2 = 0 then 27 else 28
  let d : Fin 34 → Unit := fun _ => ()
  let Q : Unit → Fin 34 → ℕ := fun _ i => if i.val % 2 = 0 then 32 else 23
  let n : Unit → ℕ := fun _ => 34
  let w : Unit → ℕ := fun _ => 5
  let Smax : Unit → ℕ := fun _ => 28
  let Qmax : Unit → ℕ := fun _ => 32
  let cls : ∀ j, Fin (n j) ≃ {i : Fin 34 // d i = j} := fun j =>
    { toFun := fun i => ⟨i, by cases j; rfl⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  apply grid_of_pure_numeric_transport102 (J := Unit) (by decide : 8 ≤ 34)
    M ?_ d Q n w Smax Qmax cls <;> decide +kernel

#print axioms centered_34_50_100_pure_quota_grid1858
end RectangularH3.EarlyTransport46
