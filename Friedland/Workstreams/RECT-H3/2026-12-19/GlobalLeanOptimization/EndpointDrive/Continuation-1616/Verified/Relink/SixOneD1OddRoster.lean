import SixOneOddBudgetD1
import Mathlib.Data.Fintype.Basic

namespace RectangularH3.FirstAxes.SixOne

def d1EvenK (k s : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 ∧ s = 0 then k-1 else if i=2 ∧ s=2 then k+1 else k

/-- Index i means the physical even donor 2i; B is its +4 receiver
reindexed among the three even receivers. -/
theorem d1OddRoster_actual
    {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3) (hU : U = 6 ∨ U = 7)
    (i : Fin 3) :
    let b := 3*k+s
    let Ki := d1EvenK k s i
    let KB := d1EvenK k s (i+2)
    let pB := if s=0 ∧ KB=k then 2 else if s=2 ∧ KB=k+1 then 3 else 0
    let pA := b-Ki-pB
    let K := Ki+1
    k ≤ K ∧ 2 ≤ pA ∧ pA ≤ 2*k+2 ∧ pA ≤ 2*b ∧ K*U ≤ 2*b+pA := by
  apply odd_actual_budget_d1 hk hs hU
  · intro h
    subst s
    fin_cases i <;> simp [d1EvenK]
  · intro h
    subst s
    simp [d1EvenK]
  · intro h
    subst s
    fin_cases i <;> simp [d1EvenK]
  · intro h hi hb
    subst s
    fin_cases i <;> simp [d1EvenK] at hi hb

#print axioms d1OddRoster_actual
end RectangularH3.FirstAxes.SixOne
