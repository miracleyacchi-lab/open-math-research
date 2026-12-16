import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.MatchingCaseThree

variable {k I J K : Type*} [Zero k]

/-- Selecting disjoint batches gives a surjection onto all batch coordinates.
One extension of the combined prescription suffices. -/
theorem select_batches (e : J × K ↪ I) :
    Function.Surjective (fun x : I → k => fun j k' => x (e (j,k'))) := by
  intro w
  let x := Function.extend e (fun p => w p.1 p.2) (fun _ => 0)
  refine ⟨x,?_⟩
  funext j k'
  exact e.injective.extend_apply _ _ (j,k')

omit [Zero k] in
/-- Independent invertible per-batch evaluations compose simultaneously.
The input constraint can be a nullspace condition; only onto-selection is
assumed, not the ability to choose its basis independently of the columns. -/
theorem eval_batches {X : Type*}
    (select : X → J → K → k) (h : Function.Surjective select)
    (eval : J → (K → k) → (K → k))
    (he : ∀ j, Function.Surjective (eval j)) :
    Function.Surjective (fun x j => eval j (select x j)) := by
  intro y
  choose z hz using fun j => he j (y j)
  obtain ⟨x,hx⟩ := h z
  exact ⟨x, by funext j; change eval j (select x j) = y j; rw [hx,hz]⟩

#print axioms select_batches
#print axioms eval_batches
end RectangularH3.MatchingCaseThree
