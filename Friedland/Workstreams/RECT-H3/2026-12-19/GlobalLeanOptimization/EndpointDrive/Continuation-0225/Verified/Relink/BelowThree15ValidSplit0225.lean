import BelowThree15Grid2333
namespace RectangularH3.Backwards107
open EarlyTransport46.BelowThree15

def belowThree15Hit2333 : Nat → Nat → Nat → Prop := fun a b c =>
  ∃ m : ℕ, 8≤m ∧ m≤10 ∧ a=15 ∧ b=2*m ∧ c=2*m+14

theorem valid_below_three15_2333 : ∀ {a b c : Nat}, Strict a b c → belowThree15Hit2333 a b c → GridSpan a b c (expected a b c) := by
  rintro a b c _ ⟨m,hl,hu,rfl,rfl,rfl⟩
  let p : Fin 3 := ⟨m-8,by omega⟩
  have hp : p.val+8=m := by dsimp [p]; omega
  have hr : expected 15 (2*m) (2*m+14)=15*m+3 := by
    simpa only [hp] using below_three15_expected2333 p
  change GridSpan 15 (2*m) (2*m+14) (expected 15 (2*m) (2*m+14))
  rw [hr]
  exact grid_below_three15_2333 hl hu


#print axioms valid_below_three15_2333
end RectangularH3.Backwards107
