import FBPlanNecessity
open scoped BigOperators
open Finset RectangularH3.DotFBWeighted
example (a d j q p u v:ℕ) (hd:1≤d)
    (rank:p+u+v+1+(j+1+v-q)*(d-1)≤a) :
    u+d*v+p+1+(d-1)*(j+1)≤a+(d-1)*q := row_charge a d j q p u v hd rank
example {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J] (U V:I→Finset J) (d j:ℕ)
    (cols:∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :
    Fintype.card J*(d*j)≤∑i,((U i).card+d*(V i).card) := total_of_column_quota U V d j cols
example {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J] (a E d j:ℕ) (q p:I→ℕ) (U V:I→Finset J)
    (hd:1≤d) (hq:(∑i,q i)+d=E+j+1) (hp:j*j≤∑i,p i)
    (rank:∀i,p i+(U i).card+(V i).card+1+(j+1+(V i).card-q i)*(d-1)≤a)
    (cols:∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :
    Fintype.card J*(d*j)+j*j+Fintype.card I+
      Fintype.card I*((d-1)*(j+1))+(d-1)*d ≤
      Fintype.card I*a+(d-1)*(E+j+1) := firstPlan_mass_necessary a E d j q p U V hd hq hp rank cols
#check @row_charge
#check @total_of_column_quota
#check @firstPlan_mass_necessary
#print axioms row_charge
#print axioms total_of_column_quota
#print axioms firstPlan_mass_necessary
