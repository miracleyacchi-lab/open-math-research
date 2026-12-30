import FAV24CycleOrder2039
import Packet34Arms2039
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

open scoped BigOperators
namespace RectangularH3.FA2039S
namespace ScalarPacketTable2039

/-- No physical matrix, label choice, complex coefficient or rank
appears in this compact arithmetic donor data. -/
structure OwnerData (a b r : ℕ) where
  M : Fin a→ℕ
  d : Fin a→ℕ
  ng : Fin a→ℕ
  k : ∀i,Fin (ng i)→ℕ
  q : ∀i,Fin (ng i)→ℕ
  sendA : ∀i,Fin (ng i)→Fin a
  sendB : ∀i,Fin (ng i)→Fin a
  bits : ∀i,Fin (ng i)→ℕ

def OwnerData.ownerOK {a b r : ℕ} (D : OwnerData a b r) : Prop :=
  3≤a ∧
  (∑i,D.M i=r) ∧
  (∀i,∑j,(D.k i j+D.q i j)=D.M i) ∧
  (∀i j,D.d i+1≤D.k i j) ∧
  (∀i j,D.q i j≤D.d i) ∧
  (∀i,b-D.M (nextOwner2039 i)+D.d i=D.M i) ∧
  (∀i,D.M i≤b) ∧
  (∀i j,D.sendA i j≠i ∧ D.sendA i j≠nextOwner2039 i) ∧
  (∀i j,D.sendB i j≠i ∧ D.sendB i j≠nextOwner2039 i)

instance {a b r : ℕ} (D : OwnerData a b r) : Decidable D.ownerOK := by
  unfold OwnerData.ownerOK
  infer_instance

/-- Original predecessor defined executably, even before ownerOK is
checked. On a≥3 it is the first accepted actual reverse-path mark. -/
def prev {a : ℕ} (g : Fin a) : Fin a :=
  ⟨if g.val=0 then a-1 else g.val-1,by have :=g.isLt;split <;> omega⟩

theorem prev_reverse {a : ℕ} (ha : 2≤a) (g : Fin a) :
    prev g=reverseOwner2039 g ⟨0,by omega⟩ := by
  apply Fin.ext
  unfold prev reverseOwner2039
  simp only
  split <;> split <;> omega

namespace OwnerData
variable {a b r : ℕ} (D : OwnerData a b r)
abbrev Group := Σi:Fin a,Fin (D.ng i)
def groupSize (h : D.Group) := D.k h.1 h.2+D.q h.1 h.2
def sendBCount (h : D.Group) (u : Fin (D.groupSize h)) : ℕ :=
  if u.val<D.k h.1 h.2 then
    FAHall2039.slot34 (D.d h.1) (D.d h.1) 0 (D.bits h.1 h.2) u.val
  else FAHall2039.slot34 (D.d h.1) (D.q h.1 h.2) (D.d h.1)
    (D.bits h.1 h.2) (u.val-D.k h.1 h.2)
def arms (g : Fin a) (h : D.Group) (u : Fin (D.groupSize h)) : ℕ :=
  (if D.sendA h.1 h.2=g then D.d h.1-D.sendBCount h u else 0)+
  (if D.sendB h.1 h.2=g then D.sendBCount h u else 0)
def active (g : Fin a) (h : D.Group) : Bool :=
  decide (∃u:Fin (D.groupSize h),0<D.arms g h u)
abbrev Active (g : Fin a) := {h:D.Group//D.active g h=true}
def ell (c : ℕ) (g : Fin a) := c-(D.M g+D.M (prev g))
def K (g : Fin a) := b-D.M g

def seatsOK (c : ℕ) (maxArm : Fin a→ℕ) : Prop :=
  ∀g:Fin a,
    D.M g+D.M (prev g)≤c ∧
    (∀i,D.K g≤D.M i) ∧
    (∀h:D.Active g,D.groupSize h.val≤D.ell c g) ∧
    (∀h:D.Active g,∀u,D.arms g h.val u≤maxArm g) ∧
    ((∑h:D.Active g,∑u,(1+D.arms g h.val u))+
      (D.ell c g-1)*maxArm g≤D.K g*D.ell c g) ∧
    (D.K g*D.ell c g≤r-D.M g-D.M (prev g)+
      ∑h:D.Active g,∑u,D.arms g h.val u)

instance (c : ℕ) (maxArm : Fin a→ℕ) : Decidable (D.seatsOK c maxArm) := by
  unfold seatsOK
  infer_instance

end OwnerData

/-- One ordinary 7.34 arithmetic donor entry; p is a mixed main+tail
packet size, not the distinct special §7.80 added relation group. -/
structure Donor where
  d : ℕ
  M : ℕ
  A : Array ℕ
  B : Array ℕ
  p : ℕ
  q : ℕ
  bits : ℕ
  deriving Inhabited

def Donor.ng (D : Donor) : ℕ := D.A.size+D.B.size+(if D.p=0 then 0 else 1)
def Donor.k (D : Donor) (j : Fin D.ng) : ℕ :=
  if j.val<D.A.size then D.A[j.val]!
  else if j.val-D.A.size<D.B.size then D.B[j.val-D.A.size]!
  else D.p-D.q
def Donor.tail (D : Donor) (j : Fin D.ng) : ℕ :=
  if j.val<D.A.size+D.B.size then 0 else D.q
def Donor.mask (D : Donor) (j : Fin D.ng) : ℕ :=
  if j.val<D.A.size then 0
  else if j.val-D.A.size<D.B.size then 2^D.d-1
  else D.bits

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  s : ℕ
  ownerIndex : Array ℕ
  maxArm : Array ℕ
  deriving Inhabited

def Row.donor (T : Array Donor) (F : Row) (i : Fin F.a) : Donor :=
  T[F.ownerIndex[i.val]!]!

def shift {a : ℕ} (i : Fin a) (j : ℕ) : Fin a :=
  ⟨(i.val+j)%a,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Row.raw (T : Array Donor) (F : Row) : OwnerData F.a F.b F.r where
  M:=fun i=>(F.donor T i).M
  d:=fun i=>(F.donor T i).d
  ng:=fun i=>(F.donor T i).ng
  k:=fun i j=>(F.donor T i).k j
  q:=fun i j=>(F.donor T i).tail j
  sendA:=fun i _=>shift i F.s
  sendB:=fun i _=>shift i (F.s+1)
  bits:=fun i j=>(F.donor T i).mask j

def Row.valid (T : Array Donor) (F : Row) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
      (F.donor T i).q≤(F.donor T i).p) ∧
  (F.raw T).ownerOK ∧ (F.raw T).seatsOK F.c (fun g=>F.maxArm[g.val]!)

instance (T : Array Donor) (F : Row) : Decidable (F.valid T) := by
  unfold Row.valid
  infer_instance

def Row.check (T : Array Donor) (F : Row) : Bool := decide (F.valid T)
theorem Row.check_sound (T : Array Donor) (F : Row) (ok : F.check T=true) : F.valid T :=
  of_decide_eq_true ok


#print axioms OwnerData.ownerOK
#print axioms OwnerData.seatsOK
#print axioms Row.valid
#print axioms Row.check_sound
#print axioms prev_reverse
end ScalarPacketTable2039
end RectangularH3.FA2039S
