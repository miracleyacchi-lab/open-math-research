import FBHallBalancedQuota
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example (d T X₀ X A B H:ℕ) (hd:1≤d) (hx:X₀≤X) (hX:X≤T) (hA:A≤H) (hB:B≤H+X)
    (check:d*(T-X₀)≤max A (B-X₀)) : d*(T-X)≤H := hall_transfer d T X₀ X A B H hd hx hX hA hB check
example {I:Type*} [Fintype I] (m d j:ℕ) (u v:I→ℕ) (hm:1≤m) (hd:1≤d)
    (fits:∀i,u i+v i≤m)
    (check:∀s:ℕ,s≤m→
      let k:=(∑i,v i)/m
      let r:=(∑i,v i)%m
      let X₀:=s*k+(s-(m-r))
      d*(j*s-X₀)≤max (∑i,min (u i) (s-v i)) ((∑i,min (u i) s)-X₀)) :
    ∃ U V:I→Finset (Fin m), (∀i,(U i).card≤u i) ∧ (∀i,(V i).card=v i) ∧
      (∀i,Disjoint (U i) (V i)) ∧
      (∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :=
  balanced_hall_quota m d j u v hm hd fits check
#check @hall_transfer
#check @balanced_hall_quota
#print axioms hall_transfer
#print axioms balanced_hall_quota
