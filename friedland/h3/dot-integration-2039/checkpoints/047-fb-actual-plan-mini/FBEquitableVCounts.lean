import FBWeightedCountQuota
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

private theorem equitable_indicator {K:Type*} [Fintype K] [DecidableEq K]
    (S:Finset K) : (∑t:K,if t∈S then (1:ℕ) else 0)=S.card := by
  classical
  rw [←Finset.sum_filter]
  simp

/-- Exact floor/ceiling column counts from a unit-balanced integral load. -/
theorem balanced_interval {J:Type*} [Fintype J] (L:J→ℕ) (k r:ℕ)
    (hm:1≤Fintype.card J) (hr:r<Fintype.card J)
    (ht:(∑t,L t)=Fintype.card J*k+r) (gap:∀x y,L x≤L y+1) :
    ∀t,k≤L t ∧ L t≤k+1 := by
  classical
  intro t
  have split:=Finset.sum_erase_add (s:=Finset.univ) (f:=L) (Finset.mem_univ t)
  have hid:(Fintype.card J-1)+1=Fintype.card J:=Nat.sub_add_cancel hm
  constructor
  · by_contra bad
    have hlow : ∀x,L x≤k:=by intro x;have :=gap x t;omega
    have rest:(∑x∈univ.erase t,L x)≤(Fintype.card J-1)*k:=by
      calc
        _ ≤∑x∈univ.erase t,k:=sum_le_sum (fun x _=>hlow x)
        _ =_:=by simp
    have hid':(Fintype.card J-1)*k+k=Fintype.card J*k:=by
      calc
        _=(Fintype.card J-1+1)*k:=by rw [Nat.add_mul,Nat.one_mul]
        _=_:=by rw [hid]
    omega
  · by_contra bad
    have hu : ∀x,k+1≤L x:=by intro x;have :=gap t x;omega
    have rest:(Fintype.card J-1)*(k+1)≤∑x∈univ.erase t,L x:=by
      calc
        _ =∑x∈univ.erase t,(k+1):=by simp
        _ ≤_:=sum_le_sum (fun x _=>hu x)
    have h1:(Fintype.card J-1)*(k+1)+(k+1)=Fintype.card J*k+Fintype.card J:=by
      calc
        _=(Fintype.card J-1+1)*(k+1):=by rw [Nat.add_mul,Nat.one_mul]
        _=Fintype.card J*(k+1):=by rw [hid]
        _=_:=by rw [Nat.mul_add,Nat.mul_one]
    omega

/-- Every subset S of colors must contain the exact minimum number of paid
incidences associated to floor/ceiling column loads with aggregate remainder r. -/
theorem equitable_subset_lower {J:Type*} [Fintype J] [DecidableEq J]
    (L:J→ℕ) (k r:ℕ) (ht:(∑t,L t)=Fintype.card J*k+r)
    (bounds:∀t,k≤L t ∧ L t≤k+1) (S:Finset J) :
    S.card*k+(S.card-(Fintype.card J-r))≤∑t∈S,L t := by
  classical
  let C:Finset J:=univ\S
  have hS:S⊆(univ:Finset J):=subset_univ _
  have ccard:C.card=Fintype.card J-S.card:=by simp [C,Finset.card_sdiff]
  have hc : S.card≤Fintype.card J:=Finset.card_le_univ S
  have cs:S.card+C.card=Fintype.card J:=by rw [ccard];omega
  have Slo:S.card*k≤∑t∈S,L t:=by
    calc
      _=∑t∈S,k:=by simp
      _≤_:=sum_le_sum (fun t _=>(bounds t).1)
  have Chi:(∑t∈C,L t)≤C.card*(k+1):=by
    calc
      _≤∑t∈C,(k+1):=sum_le_sum (fun t _=>(bounds t).2)
      _=_:=by simp
  have spl:(∑t∈C,L t)+(∑t∈S,L t)=∑t,L t:=by
    exact Finset.sum_sdiff hS
  have mulcs:=congrArg (fun n:ℕ=>n*k) cs
  simp only [Nat.add_mul] at mulcs
  simp only [Nat.mul_add,Nat.mul_one] at Chi
  omega

variable {I:Type*} [Fintype I]

/-- Prescribed physical V-row cardinalities; their column loads can be made
floor/ceiling simultaneously by actual row permutations. -/
theorem equitable_V (m:ℕ) (hm:1≤m) (v:I→ℕ) (fits:∀i,v i≤m) :
    ∃ V:I→Finset (Fin m), (∀i,(V i).card=v i) ∧
      (∀t,(∑i,v i)/m≤(univ.filter fun i=>t∈V i).card ∧
          (univ.filter fun i=>t∈V i).card≤(∑i,v i)/m+1) ∧
      (∀S:Finset (Fin m), S.card*((∑i,v i)/m)+(S.card-(m-(∑i,v i)%m))≤
          ∑t∈S,(univ.filter fun i=>t∈V i).card) := by
  classical
  choose R U hR hU hdis using fun i=>disjoint_row m (v i) 0 (by simpa using fits i)
  let w:I→Fin m→ℕ:=fun i t=>if t∈R i then 1 else 0
  have hw:∀i t,w i t≤1:=by intro i t;by_cases h:t∈R i <;> simp [w,h]
  obtain ⟨p,gap⟩:=exists_balanced w 1 hw
  let V:I→Finset (Fin m):=fun i=>univ.filter fun t=>p i t∈R i
  have hV (i:I):(V i).card=v i:=by
    have hcard:(V i).card=(R i).card:=by
      apply Finset.card_bij (fun t _=>p i t)
      · intro t ht
        exact (mem_filter.mp ht).2
      · intro x _ y _ h
        exact (p i).injective h
      · intro x hx
        refine ⟨(p i).symm x,?_ ,(p i).apply_symm_apply x⟩
        simp [V,hx]
    exact hcard.trans (hR i)
  let L:Fin m→ℕ:=fun t=>(univ.filter fun i=>t∈V i).card
  have hload (t:Fin m):L t=∑i,w i (p i t):=by
    calc
      _=∑i,if i∈(univ.filter fun i=>t∈V i) then (1:ℕ) else 0 := (equitable_indicator _).symm
      _=∑i,w i (p i t):=by simp [V,w]
  have htotal:(∑t,L t)=∑i,v i:=by
    calc
      _=∑t,∑i,w i (p i t):=sum_congr rfl (fun t _=>hload t)
      _=∑i,∑t,w i (p i t):=sum_comm
      _=∑i,∑t,w i t:=sum_congr rfl (fun i _=>Equiv.sum_comp (p i) (w i))
      _=∑i,v i:=by simp only [w,equitable_indicator,hR]
  let k:=(∑i,v i)/m
  let r:=(∑i,v i)%m
  have hr:r<m:=Nat.mod_lt _ (by omega)
  have ht:(∑t,L t)=m*k+r:=by rw [htotal];exact (Nat.mod_add_div _ _).symm.trans (Nat.add_comm _ _)
  have gapL:∀x y,L x≤L y+1:=by intro x y;rw [hload x,hload y];exact gap x y
  have hb:=balanced_interval L k r (by simpa using hm) (by simpa using hr) (by simpa using ht) gapL
  refine ⟨V,hV,?_ ,?_⟩
  · intro t;exact hb t
  · intro S
    simpa using equitable_subset_lower L k r (by simpa using ht) hb S
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.balanced_interval
#print axioms RectangularH3.DotFBWeighted.equitable_subset_lower
#print axioms RectangularH3.DotFBWeighted.equitable_V
