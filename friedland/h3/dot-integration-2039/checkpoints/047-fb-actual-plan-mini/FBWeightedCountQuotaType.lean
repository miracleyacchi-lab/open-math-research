import FBWeightedCountQuota
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example (m u v : ℕ) (h:u+v≤m) :
    ∃ U V : Finset (Fin m), U.card=u ∧ V.card=v ∧ Disjoint U V := disjoint_row m u v h
example {I : Type*} [Fintype I] (m d j : ℕ) (u v : I→ℕ)
    (hm:1≤m) (hd:1≤d) (fits:∀i,u i+v i≤m)
    (budget:m*(d*j)+(m-1)*(d-1)≤∑ i,(u i+d*v i)) :
    ∃ U V : I→Finset (Fin m),
      (∀i,(U i).card=u i) ∧ (∀i,(V i).card=v i) ∧ (∀i,Disjoint (U i) (V i)) ∧
      (∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :=
  count_quota m d j u v hm hd fits budget
#check @disjoint_row
#check @count_quota
#print axioms disjoint_row
#print axioms count_quota
