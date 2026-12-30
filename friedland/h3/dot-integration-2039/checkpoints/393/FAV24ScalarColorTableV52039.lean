import FAV24ScalarPacketTableV22039
import FAV24ColorBitsV32039

open scoped BigOperators
namespace RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
structure Packet where
  n : ℕ
  k : ℕ
  q : ℕ
  color : Array ℕ
  deriving Inhabited
structure Donor where
  d : ℕ
  M : ℕ
  groups : Array Packet
  deriving Inhabited

def Row.donor (T : Array Donor) (F : ScalarPacketTable2039.Row) (i : Fin F.a) : Donor :=
  T[F.ownerIndex[i.val]!]!
def Row.packet (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (i : Fin F.a) (j : Fin (Row.donor T F i).groups.size) : Packet :=
  (Row.donor T F i).groups[j.val]!

def alternate {a : ℕ} (x i : Fin a) : Fin a :=
  if shift i 2=x then shift i 3 else shift i 2

def Row.color (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (i : Fin F.a) (g : Fin (Row.donor T F i).groups.size) (j : ℕ) : Fin F.a :=
  shift i (F.s+(if j<(Row.packet T F i g).color.size then (Row.packet T F i g).color[j]! else 0))

def Row.rawBase (T : Array Donor) (F : ScalarPacketTable2039.Row) : OwnerData F.a F.b F.r where
  M:=fun i=>(Row.donor T F i).M
  d:=fun i=>(Row.donor T F i).d
  ng:=fun i=>(Row.donor T F i).groups.size
  k:=fun i j=>(Row.packet T F i j).k
  q:=fun i j=>(Row.packet T F i j).q
  sendA:=fun i _=>shift i 2
  sendB:=fun i _=>shift i 2
  bits:=fun _ _=>0

def Row.rawProbe (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (x : Fin F.a) : OwnerData F.a F.b F.r :=
  { Row.rawBase T F with
    sendA:=fun i _=>alternate x i
    sendB:=fun i _=>if x≠i ∧ x≠nextOwner2039 i then x else shift i 2
    bits:=fun i g=>colorIndicatorBits2039 (fun j=>decide (Row.color T F i g j=x))
      ((Row.donor T F i).d+(Row.packet T F i g).q) }

/-- One recipient only, same exact conservative capacity predicate as
the binary checker. Different probes share the owner/group partition. -/
def seatsAtOK {a b r : ℕ} (D : OwnerData a b r) (c : ℕ) (x : Fin a) (maxArm : ℕ) : Prop :=
  D.M x+D.M (prev x)≤c ∧
  (∀i,D.K x≤D.M i) ∧
  (∀h:D.Active x,D.groupSize h.val≤D.ell c x) ∧
  (∀h:D.Active x,∀u,D.arms x h.val u≤maxArm) ∧
  ((∑h:D.Active x,∑u,(1+D.arms x h.val u))+
    (D.ell c x-1)*maxArm≤D.K x*D.ell c x) ∧
  D.K x*D.ell c x≤r-D.M x-D.M (prev x)+∑h:D.Active x,∑u,D.arms x h.val u

def Row.valid (T : Array Donor) (F : ScalarPacketTable2039.Row) : Prop :=
  4≤F.a ∧ 2≤F.s ∧ F.s+2<F.a ∧
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
    ∀j:Fin (Row.donor T F i).groups.size,
      let p:=Row.packet T F i j
      p.n=p.k+p.q ∧ p.color.size=(Row.donor T F i).d+p.q ∧
        ∀v:Fin p.color.size,p.color[v.val]!<3) ∧
  (Row.rawBase T F).ownerOK ∧
  ∀x:Fin F.a,seatsAtOK (Row.rawProbe T F x) F.c x F.maxArm[x.val]!

instance {a b r : ℕ} (D : OwnerData a b r) (c : ℕ) (x : Fin a) (maxArm : ℕ) :
    Decidable (seatsAtOK D c x maxArm) := by unfold seatsAtOK;infer_instance
instance (T : Array Donor) (F : ScalarPacketTable2039.Row) :
    Decidable (Row.valid T F) := by unfold Row.valid;infer_instance

theorem shiftRead2039 {a : ℕ} (i : Fin a) {j : ℕ} (hj : j<a) :
    (shift i j).val=if i.val+j<a then i.val+j else i.val+j-a := by
  change (i.val+j)%a=if i.val+j<a then i.val+j else i.val+j-a
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem shiftInj2039 {a : ℕ} (i : Fin a) {j k : ℕ} (hj:j<a) (hk:k<a)
    (eq:shift i j=shift i k) : j=k := by
  have h:=congrArg Fin.val eq
  rw [shiftRead2039 i hj,shiftRead2039 i hk] at h
  split at h <;> split at h <;> omega

theorem shiftZero2039 {a : ℕ} (i : Fin a) : shift i 0=i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem shiftOne2039 {a : ℕ} (ha:2≤a) (i : Fin a) : shift i 1=nextOwner2039 i := by
  apply Fin.ext
  rw [shiftRead2039 i (by omega)]
  change (if i.val+1<a then i.val+1 else i.val+1-a) =
    (if i.val+1<a then i.val+1 else 0)
  split <;> omega

theorem shiftAway2039 {a : ℕ} (i : Fin a) {j : ℕ} (hj:2≤j) (hk:j<a) :
    shift i j≠i ∧ shift i j≠nextOwner2039 i := by
  have ha:2≤a := by omega
  constructor
  · intro h
    have e:=shiftInj2039 i hk (show 0<a by omega) (h.trans (shiftZero2039 i).symm)
    omega
  · intro h
    have e:=shiftInj2039 i hk (show 1<a by omega) (h.trans (shiftOne2039 ha i).symm)
    omega

theorem alternateAway2039 {a : ℕ} (ha:4≤a) (x i : Fin a) :
    alternate x i≠i ∧ alternate x i≠nextOwner2039 i ∧ alternate x i≠x := by
  unfold alternate
  split
  · rename_i h
    have hh := shiftAway2039 i (show 2≤3 by decide) (show 3<a by omega)
    exact ⟨hh.1,hh.2,fun eq=>by
      have bad:=shiftInj2039 i (by omega:3<a) (by omega:2<a) (eq.trans h.symm)
      omega⟩
  · rename_i h
    have hh := shiftAway2039 i (show 2≤2 by decide) (show 2<a by omega)
    exact ⟨hh.1,hh.2,h⟩

theorem Row.colorAway (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (h : Row.valid T F) (i : Fin F.a) (g : Fin (Row.donor T F i).groups.size) (j : ℕ) :
    Row.color T F i g j≠i ∧ Row.color T F i g j≠nextOwner2039 i := by
  have ha:=h.1
  have hs:=h.2.1
  have ht:=h.2.2.1
  have lit:∀v:Fin (Row.packet T F i g).color.size,
      (Row.packet T F i g).color[v.val]!<3 := ((h.2.2.2.2.2.1 i).2 g).2.2
  unfold Row.color
  split
  · rename_i hj
    have hl : (Row.packet T F i g).color[j]!<3 := lit ⟨j,hj⟩
    exact shiftAway2039 i (by omega) (by omega)
  · exact shiftAway2039 i (by omega) (by omega)

#print axioms shiftRead2039
#print axioms alternateAway2039
#print axioms Row.colorAway
end RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
