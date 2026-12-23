import FourS1CutP390933
import P37Deficit0853
namespace RectangularH3.Backwards107

/-- The actual new root removes the first excess at all b≥10,
and retains the old second-excess emptiness without a new Cap. -/
theorem four_p40_excess_residual0933 {b c s : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFourFirstExcess0933 4 b c)
    (he : deficit 4 b c=L 4 b+s) (hs0 : 0<s) :
    b<10 ∨ 3≤s := by
  by_cases hb : b<10
  · exact .inl hb
  have h1 : s≠1 := by
    intro h
    exact hp.2.2 ⟨rfl,by omega,by omega⟩
  have h2 : s≠2 := by
    intro h
    exact p37_no_second_excess0853 hs hp.1.1.1 (by omega)
  exact .inr (by omega)

#print axioms four_p40_excess_residual0933
end RectangularH3.Backwards107
