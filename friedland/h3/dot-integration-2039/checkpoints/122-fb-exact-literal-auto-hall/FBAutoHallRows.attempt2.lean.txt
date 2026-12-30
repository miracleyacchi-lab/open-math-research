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

/-- Same explicit Hall formula with the cardinality index literally bounded
by Fin(m+1), so it can be decided without a search over Nat or subsets. -/
def finiteBalancedHallTest (m d j:ℕ) (u v:I→ℕ) : Prop :=
  ∀s:Fin (m+1),
    let k:=(∑i,v i)/m
    let r:=(∑i,v i)%m
    let X₀:=s.val*k+(s.val-(m-r))
    d*(j*s.val-X₀)≤max (∑i,min (u i) (s.val-v i)) ((∑i,min (u i) s.val)-X₀)

omit [DecidableEq I] in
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
  0<n ∧ n+1≤E+j+1 ∧ j≤n ∧ 1≤a-(j+1) ∧
  (∀i:Fin (n+1),u i+v i≤a-(j+1)) ∧
  (∀i:Fin (n+1),i≠0→p i+v i≤q i ∧ p i≤j ∧ p i+u i+v i+d≤a ∧
    p i+u i+v i+1+(j+1+v i-q i)*(d-1)≤a) ∧
  finiteBalancedHallTest (a-(j+1)) d j u v

/-- Soundness checks the exact literal HallRows row conditions. The numerical
score heuristic need not attain its nominal charge or satisfy any extra gate. -/
theorem autoHallRowsTest_sound (a n E j:ℕ) (hit:autoHallRowsTest a n E j) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  obtain ⟨hn,hT,hj,hm,fit,rows,hall⟩:=hit
  obtain ⟨_,qt,qbound⟩:=balancedHeightRows_spec n (E+j+1) hn hT
  obtain ⟨p0,pt,_⟩:=balancedPaymentRows_spec n j hn hj
  exact ⟨hm,(qbound 0).1,(fun i=>(qbound i).1),(fun i=>(qbound i).2),
    p0,by simp [autoU,scoreU],by simp [autoV,scoreV],qt,pt.symm.le,fit,rows,
    (finiteBalancedHallTest_iff _ _ _ _ _).mp hall⟩

/-- All tests are over bounded Nat/Fin data. This is an executable arithmetic
screen; its Boolean false is never interpreted as nonexistence of a Plan. -/
def autoHallRowsDecidable (a n E j:ℕ):Decidable (autoHallRowsTest a n E j) := by
  unfold autoHallRowsTest finiteBalancedHallTest
  infer_instance

def autoHallRowsCheck (a n E j:ℕ):Bool :=
  @decide (autoHallRowsTest a n E j) (autoHallRowsDecidable a n E j)

theorem autoHallRowsCheck_sound (a n E j:ℕ) (hit:autoHallRowsCheck a n E j=true) :
    HallRows a j E (0:Fin (n+1)) (autoQ n E j) (autoP n j) (autoU a n E j) (autoV a n E j) := by
  apply autoHallRowsTest_sound
  letI : Decidable (autoHallRowsTest a n E j) := autoHallRowsDecidable a n E j
  unfold autoHallRowsCheck at hit
  exact of_decide_eq_true hit
end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.finiteBalancedHallTest_iff
#print axioms RectangularH3.DotFBWeighted.autoHallRowsTest_sound
#print axioms RectangularH3.DotFBWeighted.autoHallRowsDecidable
#print axioms RectangularH3.DotFBWeighted.autoHallRowsCheck_sound
