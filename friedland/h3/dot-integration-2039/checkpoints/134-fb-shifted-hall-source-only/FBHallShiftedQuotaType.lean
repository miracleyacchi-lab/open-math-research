import FBHallShiftedQuota
open Finset RectangularH3.DotFBWeighted
open scoped BigOperators
example (u s x:ℕ) (hx:x≤s) : min u s - min u (s-x)=x-(s-u) := shiftedLossIdentity u s x hx
example (Q k C c x:ℕ) (hk:k≤Q) (hx:x≤C) : Q*(x-c)≤k*x+(Q*(C-c)-k*C) :=
  shiftedLossBound Q k C c x hk hx
example (Q k d T X0 X B H S:ℕ) (hQ:0<Q) (hk:k≤Q) (hd:1≤d) (hx:X0≤X)
    (pay:(Q*d)*(T-X0)+k*X0+S≤Q*B) (loss:Q*B≤Q*H+k*X+S) : d*(T-X)≤H :=
  shiftedHallTransfer Q k d T X0 X B H S hQ hk hd hx pay loss
example {I:Type*} [Fintype I] (m d j:ℕ) (u v:I→ℕ) (hm:1≤m) (hd:1≤d)
    (fits:∀i,u i+v i≤m) (check:shiftedBalancedHallTest m d j u v) :
    ∃ U V:I→Finset (Fin m), (∀i,(U i).card≤u i) ∧ (∀i,(V i).card=v i) ∧
      (∀i,Disjoint (U i) (V i)) ∧
      (∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :=
  shifted_balanced_hall_quota m d j u v hm hd fits check
#check @shiftedLossIdentity
#check @shiftedLossBound
#check @shiftedHallTransfer
#check @shifted_balanced_hall_quota
#print axioms shiftedLossIdentity
#print axioms shiftedLossBound
#print axioms shiftedHallTransfer
#print axioms shifted_balanced_hall_quota
