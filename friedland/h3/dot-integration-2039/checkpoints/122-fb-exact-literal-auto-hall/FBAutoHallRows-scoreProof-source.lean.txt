import FBBalancedRowCounts
import FBHallRows

/- Deterministic maximal-score row allocations and bounded Hall test.
Only sufficient conditions are asserted. Every charge/row/cell condition is
literal original HallRows, including the original truncated rank expression. -/
namespace RectangularH3.DotFBWeighted
open Finset
open scoped BigOperators

/-- Maximal weight W given equality in the original ordinary-row rank cap. -/
def scoreWeight (a d j q p:ℕ):ℕ := a+(d-1)*q-(p+1+(d-1)*(j+1))

variable {I:Type*} [Fintype I] [DecidableEq I]

def scoreV (a d j:ℕ) (o:I) (q p:I→ℕ) (i:I):ℕ :=
  if i=o then 0 else rowMinV a (a-(j+1)) d j (q i) (p i) (scoreWeight a d j (q i) (p i))

def scoreU (a d j:ℕ) (o:I) (q p:I→ℕ) (i:I):ℕ :=
  if i=o then 0 else scoreWeight a d j (q i) (p i)-d*scoreV a d j o q p i

/-- Closed integer row scores produce the exact old HallRows certificate
whenever the literal two upper bounds and Hall capacity test hold. -/
theorem hallRows_of_score_bounds (a j E:ℕ) (o:I) (q p:I→ℕ)
    (hm:1≤a-(j+1)) (hd:2≤q o) (pos:∀i,0<q i) (top:∀i,q i≤q o)
    (po:p o=0) (total:(∑i,q i)=E+j+1) (count:j*j≤∑i,p i)
    (pbound:∀i,i≠o→p i≤j)
    (rowRoom:∀i,i≠o→p i+1+(q o-1)*(j+1)≤a+(q o-1)*q i)
    (rowFit:∀i,i≠o→p i+scoreV a (q o) j o q p i≤q i ∧
      q o*scoreV a (q o) j o q p i≤scoreWeight a (q o) j (q i) (p i))
    (hall:balancedHallTest (a-(j+1)) (q o) j (scoreU a (q o) j o q p) (scoreV a (q o) j o q p)) :
    HallRows a j E o q p (scoreU a (q o) j o q p) (scoreV a (q o) j o q p) := by
  let d:=q o
  let m:=a-(j+1)
  let v:=scoreV a d j o q p
  let u:=scoreU a d j o q p
  have uo:u o=0:=by simp [u,scoreU]
  have vo:v o=0:=by simp [v,scoreV]
  have ordinary (i:I) (hi:i≠o) : u i+v i≤m ∧
      p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
      p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a:=by
    let W:=scoreWeight a d j (q i) (p i)
    have Wexact:W+p i+1+(d-1)*(j+1)=a+(d-1)*q i:=by
      have h:=Nat.sub_add_cancel (rowRoom i hi)
      change W+(p i+1+(d-1)*(j+1))=a+(d-1)*q i at h
      omega
    have vm:v i=rowMinV a m d j (q i) (p i) W:=by
      change scoreV a d j o q p i=rowMinV a m d j (q i) (p i) W
      simp only [scoreV,if_neg hi]
    have ue:u i=W-d*v i:=by
      change scoreU a d j o q p i=W-d*v i
      simp only [scoreU,if_neg hi]
    have hpv:p i+rowMinV a m d j (q i) (p i) W≤q i:=by
      rw [←vm];exact (rowFit i hi).1
    have dv:d*rowMinV a m d j (q i) (p i) W≤W:=by
      rw [←vm];exact (rowFit i hi).2
    obtain ⟨u',fit,pv,pj,cap,rank,charge⟩:=row_charge_attained_min a m d j (q i) (p i) W hd Wexact hpv (pbound i hi) dv
    rw [←vm] at fit pv cap rank charge
    have same:u'=u i:=by rw [ue];omega
    rw [same] at fit cap rank
    exact ⟨fit,pv,pj,cap,le_of_eq rank⟩
  change HallRows a j E o q p u v
  refine ⟨hm,by omega,pos,top,po,uo,vo,total,count,?_,?_,hall⟩
  · intro i
    by_cases hi:i=o
    · rw [hi,uo,vo];simp
    · exact (ordinary i hi).1
  · intro i hi
    exact (ordinary i hi).2

/-- Same explicit Hall formula with the cardinality index literally bounded
by Fin(m+1), so it can be decided without a search over Nat or subsets. -/
def finiteBalancedHallTest (m d j:ℕ) (u v:I→ℕ) : Prop :=
  ∀s:Fin (m+1),
    let k:=(∑i,v i)/m
    let r:=(∑i,v i)%m
    let X₀:=s.val*k+(s.val-(m-r))
    d*(j*s.val-X₀)≤max (∑i,min (u i) (s.val-v i)) ((∑i,min (u i) s.val)-X₀)

theorem finiteBalancedHallTest_iff (m d j:ℕ) (u v:I→ℕ) :
    finiteBalancedHallTest m d j u v ↔ balancedHallTest m d j u v := by
  constructor
  · intro h s hs
    exact h ⟨s,Nat.lt_succ_of_le hs⟩
  · intro h s
    exact h s.val (Nat.le_of_lt_succ s.isLt)

/-- All computed rows: first highest q, zero p, then high-first balanced q and p. -/
def autoQ (n E j:ℕ):Fin (n+1)→ℕ := balancedHeightRows n (E+j+1)
def autoP (n j:ℕ):Fin (n+1)→ℕ := balancedPaymentRows n j

def autoV (a n E j:ℕ):Fin (n+1)→ℕ := scoreV a (autoQ n E j 0) j 0 (autoQ n E j) (autoP n j)
def autoU (a n E j:ℕ):Fin (n+1)→ℕ := scoreU a (autoQ n E j 0) j 0 (autoQ n E j) (autoP n j)

/-- Deterministic finite arithmetic test for the four computed row vectors.
No `∃` over row values or physical U/V membership. Failure is INCONCLUSIVE. -/
def autoHallRowsTest (a n E j:ℕ):Prop :=
  let q:=autoQ n E j
  let p:=autoP n j
  let d:=q 0
  let u:=autoU a n E j
  let v:=autoV a n E j
  0<n ∧ n+1≤E+j+1 ∧ j≤n ∧ 1≤a-(j+1) ∧ 2≤d ∧
  (∀i:Fin (n+1),i≠0→p i+1+(d-1)*(j+1)≤a+(d-1)*q i ∧
    p i+v i≤q i ∧ d*v i≤scoreWeight a d j (q i) (p i)) ∧
  finiteBalancedHallTest (a-(j+1)) d j u v

/-- Soundness of the deterministic sufficient integer test. -/
theorem autoHallRowsTest_sound (a n E j:ℕ) (hit:autoHallRowsTest a n E j) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  obtain ⟨hn,hT,hj,hm,hd,rows,hall⟩:=hit
  obtain ⟨_,qt,qbound⟩:=balancedHeightRows_spec n (E+j+1) hn hT
  obtain ⟨p0,pt,pbound⟩:=balancedPaymentRows_spec n j hn hj
  exact hallRows_of_score_bounds a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j)
    hm hd (fun i=>(qbound i).1) (fun i=>(qbound i).2) p0 qt pt.symm.le
    (fun i _=>pbound i) (fun i hi=>(rows i hi).1) (fun i hi=>(rows i hi).2)
    ((finiteBalancedHallTest_iff _ _ _ _ _).mp hall)

/-- All tests are over bounded Nat/Fin data. This is an executable arithmetic
screen; its Boolean false is never interpreted as nonexistence of a Plan. -/
def autoHallRowsCheck (a n E j:ℕ):Bool :=
  @decide (autoHallRowsTest a n E j) (by unfold autoHallRowsTest finiteBalancedHallTest;infer_instance)

theorem autoHallRowsCheck_sound (a n E j:ℕ) (hit:autoHallRowsCheck a n E j=true) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  apply autoHallRowsTest_sound
  unfold autoHallRowsCheck at hit
  exact of_decide_eq_true hit
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.hallRows_of_score_bounds
#print axioms RectangularH3.DotFBWeighted.finiteBalancedHallTest_iff
#print axioms RectangularH3.DotFBWeighted.autoHallRowsTest_sound
#print axioms RectangularH3.DotFBWeighted.autoHallRowsCheck_sound
