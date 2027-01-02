import U2RelayRaw
import U2Submission

namespace RectangularH3.U2Jan.LowLayout
open Boundary CentralPlan CentralCycle CentralRounding CentralRate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option maxRecDepth 34000

variable {a b t : ℕ}

/-- Two consecutive floor increments amount to a *single* increment of
    length two. The sharp difference bound works even across the wrap. -/
theorem spread (ha : 0<a) (b R i j : ℕ) : nextD a b R i ≤ nextD a b R j + 1 := by
  have step2 (k : ℕ) :
      rem a R (k+2)+a*(M a R k+M a R (k+1))=rem a R k + 2*R := by
    have p := step a R k
    have q := step a R (k+1)
    rw [Nat.mul_add]
    rw [show k+2=k+1+1 by omega]
    omega
  suffices M a R i+M a R (i+1)≤M a R j+M a R (j+1)+1 by unfold nextD;omega
  by_contra! ne
  have big := Nat.mul_le_mul_left a (show M a R j+M a R (j+1)+2≤M a R i+M a R (i+1) by omega)
  rw [Nat.mul_add a _ 2,Nat.mul_two] at big
  have h1 := step2 i
  have h2 := step2 j
  have ri := rem_lt ha R i
  have rj := rem_lt ha R (j+2)
  omega

def rank0 (a b t : ℕ) := (a*b*(a+b-2+t)+(2*(a+b-2)+t-1))/(2*(a+b-2)+t)
def shift (a b t : ℕ) := (2*mass a b t-b)*(mass a b t/2)

local notation "R0" => rank0 a b t
local notation "T0" => instanceTable a b t
local notation "z0" => shift a b t
local notation "m0" => mass a b t
local notation "D0" => 2*m0-b

theorem expect (lo : 5≤a) : R0=expected a b (a+b-2+t) := by
  rw [←Room.rank_eq lo]
  unfold rank0 CertificateScope.rank
  rw [show a+b-2+(a+b-2+t)=2*(a+b-2)+t by omega]

theorem d_eq (i : Fin a) : (T0).d i.val = shared59 b R0 i := by
  change nextD a b R0 i.val = shared59 b R0 i
  unfold nextD shared59 count59 next59
  split
  · rfl
  next h =>
    have eq : M a R0 (i.val+1) = M a R0 0 := by
      rw [show i.val+1=0+a by omega]
      exact (cycle (by omega) _ _).1
    rw [eq]
    rfl

structure Active (a b t : ℕ) : Prop where
  core : Core a b t
  frac : 100*t≤43*b

variable (w : Active a b t)
include w
theorem inputs : Shape T0 a m0 D0 ∧ Checks73 T0 a m0 D0 z0 ∧ CentralDirect.Direct T0 a z0 := by
  obtain ⟨lo,hi,hb,ht,hu,act,out⟩ := w.core
  exact CentralDirect.actualDirect lo hi hb ht hu act w.frac out

theorem room (i j : Fin a) : 2*(T0).d i.val + (T0).d j.val ≤ (T0).M i.val := by
  obtain ⟨s,test,_⟩ := inputs w
  have e := test.2.1
  have x := s.source i.val i.isLt
  have y := s.source j.val j.isLt
  omega

theorem split (i : Fin a) :
    let k := i.val
    (T0).M k=p T0 z0 k+e T0 z0 k+q T0 z0 k ∧ r T0 z0 k<(T0).d k ∧
    ((e T0 z0 k=0 ∧ r T0 z0 k=0) ∨ e T0 z0 k=1) ∧
    (T0).d k+6≤p T0 z0 k ∧ (T0).d k+6≤q T0 z0 k := by
  obtain ⟨_,test,_⟩ := inputs w
  obtain ⟨d,c,f⟩ := test.2.2 i.val i.isLt
  obtain ⟨a1,a2,a3⟩ := CentralColumns.split (show 0<(T0).d i.val by omega) c
  obtain ⟨l,_,pq⟩ := f i.val i.isLt
  exact ⟨a1,a2,a3,l.trans (pq _ (.inl rfl)).1,l.trans (pq _ (.inr rfl)).1⟩

def layout : Relay.Plan a where
  lo := w.core.1
  hi := w.core.2.1
  h i := (T0).d i.val
  pad i := (T0).M i.val-2*(T0).d i.val
  v i := r T0 z0 i.val
  extra i j := if j.val < p T0 z0 i.val-(T0).d i.val then 0 else
    if j.val+e T0 z0 i.val < (T0).M i.val-2*(T0).d i.val then 1 else 2
  room i j := by have := room w j i;omega
  via i := by
    have r0 := (split w i).2.1
    have up : (T0).d i.val ≤ (T0).d (Compact.A i).val+1 :=
      spread (by have := w.core.1;omega : 0<a) b R0 _ _
    omega

theorem width (i : Fin a) : (layout w).M i=count59 R0 i := by
  change 2*(T0).d i.val+((T0).M i.val-2*(T0).d i.val) = (T0).M i.val
  have := room w i i
  omega

theorem full_size : Fintype.card (layout w).Point=expected a b (a+b-2+t) := by
  rw [Relay.Plan.size,←expect w.core.1]
  exact (Finset.sum_congr rfl (fun i _ => width w i)).trans (counts59 (by have := w.core.1;omega) _)

theorem wide (i : Fin a) :
    b+(layout w).h i=(layout w).M i+(layout w).M (next59 i) := by
  rw [width,width]
  change b+(T0).d i.val=_
  have pos := ((inputs w).2.1.2.2 i.val i.isLt).1
  rw [d_eq] at pos ⊢
  unfold shared59 at *
  omega

theorem bound (i : Fin a) :
    (layout w).M i≤b ∧ (layout w).M i+(layout w).M (prev59 i)≤a+b-2+t := by
  obtain ⟨lo,hi,hb,ht,upper,_⟩ := w.core
  obtain ⟨s,_,_⟩ := inputs w
  have l := (s.source i.val i.isLt).2.1
  have y := (s.source (prev59 i).val (prev59 i).isLt).2.1
  have d := (removeFloors lo hb (by omega : a+b-2+2=a+b) hi ht (by omega) rfl
    (show m0=_ from rfl)).2.2.2
  rw [width,width]
  change (T0).M i.val≤b ∧ (T0).M i.val+(T0).M (prev59 i).val≤a+b-2+t
  omega

theorem local73 : LowPair.Local73 T0 a z0 := by
  obtain ⟨s,test,h⟩ := inputs w
  exact LowPair.all73 s test h

theorem realize (h : ∀i,(layout w).Raw i b (a+b-2+t)) : Goal a b t :=
  (layout w).from_raw (full_size w) (fun i => (wide w i).le) (bound w) h

#print axioms inputs
#print axioms spread
#print axioms full_size
#print axioms wide
#print axioms local73
#print axioms realize
end
end RectangularH3.U2Jan.LowLayout
