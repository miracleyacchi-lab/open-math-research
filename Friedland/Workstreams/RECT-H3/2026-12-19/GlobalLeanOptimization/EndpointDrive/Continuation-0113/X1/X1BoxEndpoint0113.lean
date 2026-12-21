import X1DiscreteConcavity0113
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace RectangularH3.X1

open scoped BigOperators

theorem box_nonnegative_of_witnessed_concavity0113 {I : Type*} [Fintype I] [DecidableEq I]
    (cap : I → ℕ) (f : (I → ℕ) → ℤ)
    (hconc : ∀ x, (∀ i, x i ≤ cap i) → ∀ i a b, a ≤ b → b < cap i →
      f (Function.update x i (b+1)) - f (Function.update x i b) ≤
        f (Function.update x i (a+1)) - f (Function.update x i a))
    (hvert : ∀ x, (∀ i, x i = 0 ∨ x i = cap i) → 0 ≤ f x) :
    ∀ x, (∀ i, x i ≤ cap i) → 0 ≤ f x := by
  have step : ∀ s : Finset I, ∀ x, (∀ i, x i ≤ cap i) →
      (∀ i, i ∉ s → x i = 0 ∨ x i = cap i) → 0 ≤ f x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x _ hx
      exact hvert x (fun i => hx i (by simp))
    | @insert i s hi ih =>
      intro x hx he
      have hend (b : ℕ) (hb : b = 0 ∨ b = cap i) : 0 ≤ f (Function.update x i b) := by
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j; rw [Function.update_self]; rcases hb with h | h <;> omega
          · simpa [Function.update_of_ne hj] using hx j
        · intro j hj
          by_cases hji : j = i
          · subst j; simpa using hb
          · simpa [Function.update_of_ne hji] using
              he j (by simp [hji,hj])
      have h := endpoint_lower_of_discrete_concavity0113
        (fun b => f (Function.update x i b)) (cap i) (hconc x hx i) (x i) (hx i)
      have hf : Function.update x i (x i) = x := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Function.update_of_ne hj]
      rw [hf] at h
      exact (le_min (hend 0 (Or.inl rfl)) (hend (cap i) (Or.inr rfl))).trans h
  intro x hx
  exact step Finset.univ x hx (fun i hi => False.elim (hi (Finset.mem_univ i)))

end RectangularH3.X1
#print axioms RectangularH3.X1.box_nonnegative_of_witnessed_concavity0113
