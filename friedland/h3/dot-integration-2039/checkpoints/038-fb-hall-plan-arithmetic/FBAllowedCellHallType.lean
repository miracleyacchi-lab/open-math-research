import FBAllowedCellHall
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A:I→Finset J) (cap:I→ℕ) (demand:J→ℕ)
    (hall:∀ S:Finset J, (∑t∈S,demand t) ≤ ∑i,min (cap i) ((A i)∩S).card) :
    ∃ U:I→Finset J, (∀i,U i⊆A i) ∧ (∀i,(U i).card≤cap i) ∧
      (∀t,(univ.filter fun i=>t∈U i).card=demand t) := allowed_cell_cover A cap demand hall
#check @allowed_cell_cover
#print axioms allowed_cell_cover
