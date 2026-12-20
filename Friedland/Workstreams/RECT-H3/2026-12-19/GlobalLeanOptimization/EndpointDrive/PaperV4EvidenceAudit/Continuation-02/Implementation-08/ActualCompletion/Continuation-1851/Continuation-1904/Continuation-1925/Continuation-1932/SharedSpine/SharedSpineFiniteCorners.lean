import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

namespace RectangularH3.SharedSpine
/-- All arithmetic in this final scalar test is signed: negative numerator
is permitted and correctly forces failure of contact feasibility. -/
def finalCornerRejected (k f e l r c m : ℤ) : Prop :=
  let x := ((r-c)*m-(r*l-c*e)-1)/(c-l+m)
  x < 0 ∨ (x < f ∧ k*m*(f-x) > (e-m-x)*(m+x))

instance (k f e l r c m : ℤ) : Decidable (finalCornerRejected k f e l r c m) := by
  unfold finalCornerRejected
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem final_corner_7_54 (i : Fin 5) (j : Fin 58) :
    finalCornerRejected 10 10 69 59 309 (260+i.val) (1+j.val) := by
  have h : ∀ (i : Fin 5) (j : Fin 58),
      finalCornerRejected 10 10 69 59 309 (260+i.val) (1+j.val) := by decide
  exact h i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem final_corner_7_55 (i : Fin 5) (j : Fin 59) :
    finalCornerRejected 10 10 70 60 315 (266+i.val) (1+j.val) := by
  have h : ∀ (i : Fin 5) (j : Fin 59),
      finalCornerRejected 10 10 70 60 315 (266+i.val) (1+j.val) := by decide
  exact h i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 450000 in
theorem final_corner_11_48 (i : Fin 7) (j : Fin 56) :
    finalCornerRejected 9 10 67 57 461 (386+i.val) (1+j.val) := by
  have h : ∀ (i : Fin 7) (j : Fin 56),
      finalCornerRejected 9 10 67 57 461 (386+i.val) (1+j.val) := by decide
  exact h i j

#print axioms final_corner_7_54
#print axioms final_corner_7_55
#print axioms final_corner_11_48
end RectangularH3.SharedSpine
