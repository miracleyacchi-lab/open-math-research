import FBWeightedBinaryReserve
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example {I J : Type*} [Fintype I] [Fintype J] (w:I→J→ℕ) (cap:ℕ) (hJ:1≤Fintype.card J)
    (hw:∀i t,w i t≤1) (budget:(∑i, ∑t,w i t)≤Fintype.card J*cap) :
    ∃ p:I→Equiv.Perm J, ∀t,(∑i,w i (p i t))≤cap := exists_ceiling_one w cap hJ hw budget
example (n m cap:ℕ) (need:Fin m→ℕ) (hn:1≤n) (hneed:∀t,need t≤n)
    (budget:(∑t,need t)≤n*cap) :
    ∃ U:Fin n→Finset (Fin m), (∀i,(U i).card≤cap) ∧
      (∀t,(univ.filter fun i=>t∈U i).card=need t) := binary_reserve_cover n m cap need hn hneed budget
#check @exists_ceiling_one
#check @binary_reserve_cover
#print axioms exists_ceiling_one
#print axioms binary_reserve_cover
