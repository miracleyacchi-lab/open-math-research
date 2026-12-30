import FBEquitableVCounts
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example {J:Type*} [Fintype J] (L:J→ℕ) (k r:ℕ)
    (hm:1≤Fintype.card J) (hr:r<Fintype.card J)
    (ht:(∑t,L t)=Fintype.card J*k+r) (gap:∀x y,L x≤L y+1) :
    ∀t,k≤L t ∧ L t≤k+1 := balanced_interval L k r hm hr ht gap
example {J:Type*} [Fintype J] [DecidableEq J] (L:J→ℕ) (k r:ℕ)
    (ht:(∑t,L t)=Fintype.card J*k+r) (bounds:∀t,k≤L t ∧ L t≤k+1) (S:Finset J) :
    S.card*k+(S.card-(Fintype.card J-r))≤∑t∈S,L t := equitable_subset_lower L k r ht bounds S
example {I:Type*} [Fintype I] (m:ℕ) (hm:1≤m) (v:I→ℕ) (fits:∀i,v i≤m) :
    ∃ V:I→Finset (Fin m), (∀i,(V i).card=v i) ∧
      (∀t,(∑i,v i)/m≤(univ.filter fun i=>t∈V i).card ∧
          (univ.filter fun i=>t∈V i).card≤(∑i,v i)/m+1) ∧
      (∀S:Finset (Fin m), S.card*((∑i,v i)/m)+(S.card-(m-(∑i,v i)%m))≤
          ∑t∈S,(univ.filter fun i=>t∈V i).card) := equitable_V m hm v fits
#check @balanced_interval
#check @equitable_subset_lower
#check @equitable_V
#print axioms balanced_interval
#print axioms equitable_subset_lower
#print axioms equitable_V
