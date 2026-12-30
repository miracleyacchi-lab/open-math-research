import FBWeightedCountQuota

/- Exact necessary arithmetic for the ORIGINAL V24 firstPlan row inequalities.
No assertion of geometric failure or full residual nonmembership is made. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

/-- Signed weighted row upper bound in entirely natural-number form.
The crucial subtraction in the original row rank bound is truncated at zero. -/
theorem row_charge (a d j q p u v:ℕ) (hd:1≤d)
    (rank:p+u+v+1+(j+1+v-q)*(d-1)≤a) :
    u+d*v+p+1+(d-1)*(j+1)≤a+(d-1)*q := by
  have h : j+1+v≤q+(j+1+v-q) := by omega
  have hm:=Nat.mul_le_mul_left (d-1) h
  have hv : (d-1)*v+v=d*v := by
    calc
      _=(d-1+1)*v := by rw [Nat.add_mul,Nat.one_mul]
      _=d*v := by rw [Nat.sub_add_cancel hd]
  rw [Nat.mul_comm (j+1+v-q) (d-1)] at rank
  simp only [Nat.mul_add,Nat.mul_one] at hm ⊢
  omega

private theorem necessity_indicator {K:Type*} [Fintype K] [DecidableEq K]
    (S:Finset K) : (∑ t:K, if t∈S then (1:ℕ) else 0)=S.card := by
  classical
  rw [← Finset.sum_filter]
  simp

variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Every literal column quota pays the total weighted color debt. -/
theorem total_of_column_quota (U V:I→Finset J) (d j:ℕ)
    (cols:∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :
    Fintype.card J*(d*j)≤∑i,((U i).card+d*(V i).card) := by
  classical
  let ucol:J→ℕ:=fun t=>(univ.filter fun i=>t∈U i).card
  let vcol:J→ℕ:=fun t=>(univ.filter fun i=>t∈V i).card
  have double (A:I→Finset J) : (∑t,(univ.filter fun i=>t∈A i).card)=∑i,(A i).card := by
    calc
      _=∑t,∑i,if i∈(univ.filter fun i=>t∈A i) then (1:ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        exact (necessity_indicator _).symm
      _=∑t,∑i,if t∈A i then (1:ℕ) else 0 := by simp
      _=∑i,∑t,if t∈A i then (1:ℕ) else 0 := Finset.sum_comm
      _=∑i,(A i).card := by simp only [necessity_indicator]
  have one (t:J) : d*j≤ucol t+d*vcol t := by
    have h:=cols t
    change d*(j-vcol t)≤ucol t at h
    by_cases hv:j≤vcol t
    · exact (Nat.mul_le_mul_left d hv).trans (Nat.le_add_left _ _)
    · have hsplit : d*(j-vcol t)+d*vcol t=d*j := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : vcol t≤j)]
      omega
  calc
    _=∑_t:J,d*j := by simp
    _≤∑t,(ucol t+d*vcol t) := Finset.sum_le_sum (fun t _=>one t)
    _=(∑i,(U i).card)+d*(∑i,(V i).card) := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,ucol,vcol,double]
    _=∑i,((U i).card+d*(V i).card) := by rw [Finset.sum_add_distrib,Finset.mul_sum]

/-- Aggregate necessary constraint for all ordinary rows of firstPlan.
I consists of the ordinary (non-distinguished) output rows; its cardinal is b−1
in the actual H3 use. The distinguished row contributes q=d and no p,U,V.
This inequality is necessary even when the row allocations are completely
arbitrary and non-balanced. -/
theorem firstPlan_mass_necessary (a E d j:ℕ) (q p:I→ℕ) (U V:I→Finset J)
    (hd:1≤d) (hq:(∑i,q i)+d=E+j+1) (hp:j*j≤∑i,p i)
    (rank:∀i,p i+(U i).card+(V i).card+1+(j+1+(V i).card-q i)*(d-1)≤a)
    (cols:∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) :
    Fintype.card J*(d*j)+j*j+Fintype.card I+
      Fintype.card I*((d-1)*(j+1))+(d-1)*d ≤
      Fintype.card I*a+(d-1)*(E+j+1) := by
  classical
  let W:I→ℕ:=fun i=>(U i).card+d*(V i).card
  have row (i:I) : W i+p i+1+(d-1)*(j+1)≤a+(d-1)*q i := row_charge a d j (q i) (p i) (U i).card (V i).card hd (rank i)
  have sumrow' : (∑i,W i)+(∑i,p i)+Fintype.card I+
      Fintype.card I*((d-1)*(j+1)) ≤ Fintype.card I*a+(d-1)*(∑i,q i) := by
    have sumrow := Finset.sum_le_sum (fun i (_:i∈(univ:Finset I))=>row i)
    simpa [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] using sumrow
  have mass := total_of_column_quota U V d j cols
  change Fintype.card J*(d*j)≤∑i,W i at mass
  calc
    _ ≤ (∑i,W i)+(∑i,p i)+Fintype.card I+Fintype.card I*((d-1)*(j+1))+(d-1)*d := by omega
    _ ≤ Fintype.card I*a+(d-1)*(∑i,q i)+(d-1)*d := Nat.add_le_add_right sumrow' _
    _ = _ := by rw [Nat.add_assoc,← Nat.mul_add,hq]

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.row_charge
#print axioms RectangularH3.DotFBWeighted.total_of_column_quota
#print axioms RectangularH3.DotFBWeighted.firstPlan_mass_necessary
