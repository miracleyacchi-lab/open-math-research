import FBHallBalancedQuota

/- SOURCE ONLY (untested). Stronger forced-overlap shifted scaled dual Hall.
   Exact lower and upper row intersection bounds. Failure is inconclusive.
   No new cut. This independent source does not import unshifted candidate. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators
variable {I:Type*} [Fintype I]

/-- Exact loss caused by x unavailable cells in a subset of size s. -/
theorem shiftedLossIdentity (u s x:ℕ) (hx:x≤s) :
    min u s - min u (s-x)=x-(s-u) := by
  by_cases hus:u≤s
  · rw [min_eq_left hus]
    by_cases h:u≤s-x
    · rw [min_eq_left h];omega
    · rw [min_eq_right (by omega : s-x≤u)];omega
  · rw [min_eq_right (by omega : s≤u),min_eq_right (by omega : s-x≤u)]
    omega

/-- Secant/dual bound, expressed without rationals or division. -/
theorem shiftedLossBound (Q k C c x:ℕ) (hk:k≤Q) (hx:x≤C) :
    Q*(x-c)≤k*x+(Q*(C-c)-k*C) := by
  by_cases h:x≤c
  · simp [Nat.sub_eq_zero_of_le h]
  have hc:c≤C:=by omega
  have xeq:Q*(x-c)+Q*c=Q*x:=by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega:c≤x)]
  have Ceq:Q*(C-c)+Q*c=Q*C:=by rw [←Nat.mul_add,Nat.sub_add_cancel hc]
  have xsplit:(Q-k)*x+k*x=Q*x:=by rw [←Nat.add_mul,Nat.sub_add_cancel hk]
  have Csplit:(Q-k)*C+k*C=Q*C:=by rw [←Nat.add_mul,Nat.sub_add_cancel hk]
  have mono:=Nat.mul_le_mul_left (Q-k) hx
  omega

/-- Monotonic transfer from the minimum equitable intersection X0 to the
actual X, cancelling the same nonnegative dual compensation. -/
theorem shiftedHallTransfer (Q k d T X0 X B H S:ℕ)
    (hQ:0<Q) (hk:k≤Q) (hd:1≤d) (hx:X0≤X)
    (pay:(Q*d)*(T-X0)+k*X0+S≤Q*B)
    (loss:Q*B≤Q*H+k*X+S) : d*(T-X)≤H := by
  by_cases hzero:T≤X
  · simp [Nat.sub_eq_zero_of_le hzero]
  have hsplit:T-X0=(T-X)+(X-X0):=by omega
  have hXeq:X=X0+(X-X0):=by omega
  have hqle:Q≤Q*d:=by simpa using Nat.mul_le_mul_left Q hd
  have hkdiff:k*(X-X0)≤(Q*d)*(X-X0):=Nat.mul_le_mul_right _ (hk.trans hqle)
  rw [hsplit,Nat.mul_add] at pay
  have hkX:k*X=k*X0+k*(X-X0):=by
    calc
      _=k*(X0+(X-X0)):=congrArg (fun z=>k*z) hXeq
      _=_:=Nat.mul_add _ _ _
  have cross:(Q*d)*(T-X)≤Q*H:=by omega
  rw [Nat.mul_assoc] at cross
  exact Nat.le_of_mul_le_mul_left cross hQ

def forcedOverlap (m s v:ℕ):ℕ := s-(m-v)

def shiftedLossCost (m Q k s u v:ℕ):ℕ :=
  let A:=forcedOverlap m s v
  let C:=min v s-A
  Q*(C-(s-A-u))-k*C

/-- Shift by every forced intersection, preserving the exact actual need. -/
def shiftedBalancedHallTest (m d j:ℕ) (u v:I→ℕ) : Prop :=
  ∀s:ℕ,s≤m→
    let K:=(∑i,v i)/m
    let R:=(∑i,v i)%m
    let X0:=s*K+(s-(m-R))
    let Fsum:=∑i,forcedOverlap m s (v i)
    let Y0:=X0-Fsum
    let T:=j*s-Fsum
    T≤Y0 ∨ ∃Q k:ℕ,0<Q ∧ k≤Q ∧
      (Q*d)*(T-Y0)+k*Y0+(∑i,shiftedLossCost m Q k s (u i) (v i))≤
        Q*(∑i,min (u i) (s-forcedOverlap m s (v i)))

/-- Actual disjoint U,V from the stronger forced-overlap shifted-dual gate. V row counts exact; U counts at most
the provided caps (enough because every old row condition is upper-monotone in U).
The displayed column inequality is the literal original firstPlan quota. -/
theorem shifted_balanced_hall_quota (m d j:ℕ) (u v:I→ℕ) (hm:1≤m) (hd:1≤d)
    (fits:∀i,u i+v i≤m) (check:shiftedBalancedHallTest m d j u v) :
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
    have subeq:(∑t∈S,(j-L t))=j*s-X:=by
      have hsum : (∑t∈S,(j-L t))+(∑t∈S,L t)=j*s:=by
        rw [←Finset.sum_add_distrib]
        have eq : ∀t∈S,j-L t+L t=j:=fun t _=>Nat.sub_add_cancel (hLj t)
        rw [Finset.sum_congr rfl eq];simp [s,Nat.mul_comm]
      rw [←Xeq] at hsum
      omega
    have needSum:(∑t∈S,need t)=d*(j*s-X):=by simp only [need,← Finset.mul_sum,subeq]
    let H:=∑i,min (u i) ((A i)∩S).card
    have hs:s≤m:=by simpa [s] using Finset.card_le_univ S
    let l:I→ℕ:=fun i=>forcedOverlap m s (v i)
    let Fsum:=∑i,l i
    let y:I→ℕ:=fun i=>x i-l i
    let Y:=∑i,y i
    let Y₀:=X₀-Fsum
    let T:=j*s-Fsum
    have xl (i:I):l i≤x i:=by
      have cardA:(A i).card=m-v i:=by
        dsimp [A]
        rw [Finset.card_sdiff]
        simp [hV i]
      have cBound:=card_le_card (inter_subset_left : (A i)∩S⊆A i)
      rw [acard i,cardA] at cBound
      change s-(m-v i)≤x i
      omega
    have xy (i:I):y i+l i=x i:=Nat.sub_add_cancel (xl i)
    have sumXY:Y+Fsum=X:=by
      change (∑i,y i)+(∑i,l i)=∑i,x i
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _=>xy i)
    have hY₀:Y₀≤Y:=by
      change X₀-Fsum≤Y
      omega
    have needEq:j*s-X=T-Y:=by
      change j*s-X=(j*s-Fsum)-Y
      omega
    have hcheck:T≤Y₀ ∨ ∃Q kq:ℕ,0<Q ∧ kq≤Q ∧
        (Q*d)*(T-Y₀)+kq*Y₀+(∑i,shiftedLossCost m Q kq s (u i) (v i))≤
          Q*(∑i,min (u i) (s-l i)):=check s hs
    rw [needSum,needEq]
    rcases hcheck with hzero | ⟨Q,kq,hQ,hkq,hpay⟩
    · have z:T≤Y:=hzero.trans hY₀
      simp [Nat.sub_eq_zero_of_le z]
    · have per (i:I):Q*min (u i) (s-l i)≤
          Q*min (u i) ((A i)∩S).card+kq*y i+shiftedLossCost m Q kq s (u i) (v i):=by
        have available:((A i)∩S).card=(s-l i)-y i:=by
          rw [acard]
          have e:=xy i
          omega
        rw [available]
        have yS:y i≤s-l i:=Nat.sub_le_sub_right (xiS i) _
        have yC:y i≤min (v i) s-l i:=Nat.sub_le_sub_right (le_min (xiV i) (xiS i)) _
        have lo:=shiftedLossIdentity (u i) (s-l i) (y i) yS
        have bound:=shiftedLossBound Q kq (min (v i) s-l i) (s-l i-u i) (y i) hkq yC
        have hmin:min (u i) ((s-l i)-y i)≤min (u i) (s-l i):=
          min_le_min_left _ (Nat.sub_le _ _)
        have eq:Q*(min (u i) (s-l i)-min (u i) ((s-l i)-y i))+
            Q*min (u i) ((s-l i)-y i)=Q*min (u i) (s-l i):=by
          rw [←Nat.mul_add,Nat.sub_add_cancel hmin]
        rw [lo] at eq
        change Q*min (u i) (s-l i)≤Q*min (u i) ((s-l i)-y i)+kq*y i+
          (Q*((min (v i) s-l i)-(s-l i-u i))-kq*(min (v i) s-l i))
        omega
      have hsum:=Finset.sum_le_sum (fun i (_:i∈(univ:Finset I))=>per i)
      have hLoss:Q*(∑i,min (u i) (s-l i))≤Q*H+kq*Y+(∑i,shiftedLossCost m Q kq s (u i) (v i)):=by
        simpa only [Finset.sum_add_distrib,←Finset.mul_sum,H,Y] using hsum
      exact shiftedHallTransfer Q kq d T Y₀ Y _ H _ hQ hkq hd hY₀ hpay hLoss
  obtain ⟨U,hUA,hU,hcover⟩:=allowed_cell_cover A u need gate
  refine ⟨U,V,hU,hV,?_,?_⟩
  · intro i
    apply Finset.disjoint_left.mpr
    intro t ht hv
    exact (Finset.mem_sdiff.mp (hUA i ht)).2 hv
  · intro t
    rw [hcover t]
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.shiftedLossIdentity
#print axioms RectangularH3.DotFBWeighted.shiftedLossBound
#print axioms RectangularH3.DotFBWeighted.shiftedHallTransfer
#print axioms RectangularH3.DotFBWeighted.shifted_balanced_hall_quota
