import FBAllowedCellHall
import FBEquitableVCounts

/- Pure exact sufficient Hall gate for V24 integer row quotas. Unlike the earlier
weighted-spread margin, this handles known positive actual plans near exact debt.
No per-cell graph input or unverified maxflow is required. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

variable {I:Type*} [Fintype I]

/-- Symmetry-based explicit sufficient Hall bound, checked only for subset
cardinalities s and the true row counts. -/
def balancedHallTest (m d j:ℕ) (u v:I→ℕ) : Prop :=
  ∀s:ℕ,s≤m→
    let k:=(∑i,v i)/m
    let r:=(∑i,v i)%m
    let X₀:=s*k+(s-(m-r))
    d*(j*s-X₀)≤max (∑i,min (u i) (s-v i)) ((∑i,min (u i) s)-X₀)

/-- Pointwise transfer of the explicit two-form lower bound from the worst
possible (smallest) intersection count X₀ to its actual value X. -/
theorem hall_transfer (d T X₀ X A B H:ℕ) (hd:1≤d)
    (hx:X₀≤X) (_hX:X≤T) (hA:A≤H) (hB:B≤H+X)
    (check:d*(T-X₀)≤max A (B-X₀)) : d*(T-X)≤H := by
  by_cases h1:d*(T-X₀)≤A
  · exact (Nat.mul_le_mul_left d (Nat.sub_le_sub_left hx _)).trans (h1.trans hA)
  · have hb:d*(T-X₀)≤B-X₀:=by omega
    by_cases zero:T≤X
    · simp [Nat.sub_eq_zero_of_le zero]
    · have hp:0<d*(T-X₀):=Nat.mul_pos (by omega) (by omega)
      have hsum:X₀+d*(T-X₀)≤B:=by omega
      have hsplit:T-X₀=(T-X)+(X-X₀):=by omega
      have hmul:X-X₀≤d*(X-X₀):=by simpa using Nat.mul_le_mul_right (X-X₀) hd
      rw [hsplit,Nat.mul_add] at hsum
      omega

private theorem hall_indicator {K:Type*} [Fintype K] [DecidableEq K]
    (S:Finset K) : (∑t:K,if t∈S then (1:ℕ) else 0)=S.card := by
  classical
  rw [←Finset.sum_filter]
  simp

/-- Actual disjoint U,V sets. V row counts are exact; U row counts are at most
the provided caps (enough because every old row condition is upper-monotone in U).
The displayed column inequality is the literal original firstPlan quota. -/
theorem balanced_hall_quota (m d j:ℕ) (u v:I→ℕ) (hm:1≤m) (hd:1≤d)
    (fits:∀i,u i+v i≤m) (check:balancedHallTest m d j u v) :
    ∃ U V:I→Finset (Fin m), (∀i,(U i).card≤u i) ∧ (∀i,(V i).card=v i) ∧
      (∀i,Disjoint (U i) (V i)) ∧
      (∀t,d*(j-(univ.filter fun i=>t∈V i).card)≤(univ.filter fun i=>t∈U i).card) := by
  classical
  obtain ⟨V,hV,hload,hsub⟩:=equitable_V m hm v (fun i=>(Nat.le_add_left _ _).trans (fits i))
  let k:=(∑i,v i)/m
  let r:=(∑i,v i)%m
  let L:Fin m→ℕ:=fun t=>(univ.filter fun i=>t∈V i).card
  by_cases hjk:j≤k
  · refine ⟨fun _=>∅,V,by intro i;simp,hV,by intro i;simp,?_⟩
    intro t
    have hlow:j≤L t:=hjk.trans (hload t).1
    simp [show j-(univ.filter fun i=>t∈V i).card=0 from Nat.sub_eq_zero_of_le hlow]
  have hLj (t:Fin m):L t≤j:=(hload t).2.trans (by omega)
  let A:I→Finset (Fin m):=fun i=>univ\V i
  let need:Fin m→ℕ:=fun t=>d*(j-L t)
  have gate:∀S:Finset (Fin m), (∑t∈S,need t)≤∑i,min (u i) ((A i)∩S).card:=by
    intro S
    let s:=S.card
    let x:I→ℕ:=fun i=>((V i)∩S).card
    let X:=∑i,x i
    let X₀:=s*k+(s-(m-r))
    have xiV (i:I):x i≤v i:=(card_le_card inter_subset_left).trans_eq (hV i)
    have xiS (i:I):x i≤s:=card_le_card inter_subset_right
    have acard (i:I):((A i)∩S).card=s-x i:=by
      have eq:(A i)∩S=S\(V i∩S):=by
        ext t
        by_cases hv:t∈V i <;> by_cases hs:t∈S <;> simp [A,hv,hs]
      rw [eq,Finset.card_sdiff]
      simp [inter_assoc,s,x]
    have Xeq:X=∑t∈S,L t:=by
      calc
        _=∑i,∑t∈S,if t∈V i then (1:ℕ) else 0:=by
          apply Finset.sum_congr rfl
          intro i _
          change ((V i)∩S).card=∑t∈S,if t∈V i then (1:ℕ) else 0
          rw [←Finset.sum_filter]
          have eq:S.filter (fun t=>t∈V i)=V i∩S:=by ext t;simp [and_comm]
          rw [eq];simp
        _=∑t∈S,∑i,if t∈V i then (1:ℕ) else 0:=sum_comm
        _=∑t∈S,L t:=by
          apply Finset.sum_congr rfl
          intro t _
          rw [←Finset.sum_filter];simp [L]
    have hX₀:X₀≤X:=by rw [Xeq];exact hsub S
    have hX:X≤j*s:=by
      rw [Xeq]
      calc
        _≤∑t∈S,j:=sum_le_sum (fun t _=>hLj t)
        _=_:=by simp [s,Nat.mul_comm]
    have subeq:(∑t∈S,(j-L t))=j*s-X:=by
      have hsum : (∑t∈S,(j-L t))+(∑t∈S,L t)=j*s:=by
        rw [←Finset.sum_add_distrib]
        have eq : ∀t∈S,j-L t+L t=j:=fun t _=>Nat.sub_add_cancel (hLj t)
        rw [Finset.sum_congr rfl eq];simp [s,Nat.mul_comm]
      rw [←Xeq] at hsum
      omega
    have needSum:(∑t∈S,need t)=d*(j*s-X):=by simp only [need,← Finset.mul_sum,subeq]
    let H:=∑i,min (u i) ((A i)∩S).card
    have lowA:(∑i,min (u i) (s-v i))≤H:=by
      apply Finset.sum_le_sum
      intro i _
      rw [acard]
      exact min_le_min_left _ (Nat.sub_le_sub_left (xiV i) _)
    have lowB:(∑i,min (u i) s)≤H+X:=by
      have per (i:I):min (u i) s≤min (u i) ((A i)∩S).card+x i:=by
        rw [acard]
        have hx:=xiS i
        omega
      have hsum:=Finset.sum_le_sum (fun i (_:i∈(univ:Finset I))=>per i)
      simpa only [Finset.sum_add_distrib,H,X] using hsum
    have hs:s≤m:=by simpa [s] using Finset.card_le_univ S
    have hcheck:d*(j*s-X₀)≤max (∑i,min (u i) (s-v i)) ((∑i,min (u i) s)-X₀):=check s hs
    rw [needSum]
    exact hall_transfer d (j*s) X₀ X _ _ H hd hX₀ hX lowA lowB hcheck
  obtain ⟨U,hUA,hU,hcover⟩:=allowed_cell_cover A u need gate
  refine ⟨U,V,hU,hV,?_,?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro t ht hv
    exact (Finset.mem_sdiff.mp (hUA i ht)).2 hv
  · intro t
    rw [hcover t]
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.hall_transfer
#print axioms RectangularH3.DotFBWeighted.balanced_hall_quota
