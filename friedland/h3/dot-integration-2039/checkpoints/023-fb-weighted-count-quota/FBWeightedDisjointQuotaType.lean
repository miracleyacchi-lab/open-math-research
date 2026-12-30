import FBWeightedDisjointQuota
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (U V : I → Finset J) (d j : ℕ) (hd : 1 ≤ d) (hJ : 1 ≤ Fintype.card J)
    (dis : ∀ i, Disjoint (U i) (V i))
    (budget : Fintype.card J*(d*j)+(Fintype.card J-1)*(d-1) ≤ ∑ i, ((U i).card+d*(V i).card)) :
    ∃ U' V' : I → Finset J,
      (∀ i, (U' i).card=(U i).card) ∧ (∀ i, (V' i).card=(V i).card) ∧
      (∀ i, Disjoint (U' i) (V' i)) ∧
      (∀ t, d*(j-(univ.filter fun i=>t∈V' i).card)≤(univ.filter fun i=>t∈U' i).card) :=
  disjoint_quota U V d j hd hJ dis budget
#check @disjoint_quota
#print axioms disjoint_quota
