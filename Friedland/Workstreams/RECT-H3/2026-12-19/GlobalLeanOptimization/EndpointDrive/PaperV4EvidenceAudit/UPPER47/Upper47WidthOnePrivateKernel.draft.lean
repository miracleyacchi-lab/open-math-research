import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.External.Upper47

open scoped BigOperators

/-- A source group has one terminal label and a label for every dedicated
high pivot. The remaining high directions have one singleton apiece.
The chosen evaluator rows may meet the latter high directions: their
group contributions are combinations of the private differences because
each group sum is low.  This is the unreduced high-coordinate equation. -/
def widthOnePrivateTest {K G J H : Type*} [Field K]
    [Fintype G] [Fintype J] (cross : H → G → J → K)
    (x : (G × Option J) ⊕ H → K) (r : (G×J) ⊕ H) : K :=
  match r with
  | .inl (g,j) => x (.inl (g,some j)) - x (.inl (g,none))
  | .inr h => x (.inr h) + ∑ g, ∑ j, cross h g j *
        (x (.inl (g,some j)) - x (.inl (g,none)))

def widthOneConstantLift {K G J H : Type*} [Zero K] (v : G → K) :
    (G×Option J) ⊕ H → K :=
  Sum.elim (fun x => v x.1) (fun _ => 0)

/-- No solutions are discarded by reducing to constant coefficients on
groups. In particular no coefficient at a reserved high singleton can
survive the literal high equations. -/
theorem widthOnePrivateTest_kernel {K G J H : Type*} [Field K]
    [Fintype G] [Fintype J] (cross : H → G → J → K)
    (x : (G×Option J) ⊕ H → K) :
    widthOnePrivateTest cross x = 0 ↔ ∃ v : G → K, x = widthOneConstantLift v := by
  constructor
  · intro h
    have hp (g : G) (j : J) :
        x (.inl (g,some j)) = x (.inl (g,none)) :=
      sub_eq_zero.mp (congrFun h (.inl (g,j)))
    have hs (j : H) : x (.inr j) = 0 := by
      simpa [widthOnePrivateTest, hp] using congrFun h (.inr j)
    refine ⟨fun g => x (.inl (g,none)),?_⟩
    funext j
    rcases j with ⟨g,j⟩|j
    · cases j with
      | none => rfl
      | some i => exact hp g i
    · exact hs j
  · rintro ⟨v,rfl⟩
    funext r
    rcases r with ⟨g,j⟩|h <;> simp [widthOnePrivateTest,widthOneConstantLift]

#print axioms widthOnePrivateTest_kernel
end RectangularH3.External.Upper47
