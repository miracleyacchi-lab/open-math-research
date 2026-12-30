import FAV24ScalarPacketTableV22039

open scoped BigOperators
namespace RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable

/-- Compact scalar-only original S2 packet, including exact old local
seat indices (for inactive sides these unused values are ignored). -/
structure Packet where
  n : ℕ
  k : ℕ
  q : ℕ
  mask : ℕ
  seatA : Array ℕ
  seatB : Array ℕ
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
def Row.raw (T : Array Donor) (F : ScalarPacketTable2039.Row) : OwnerData F.a F.b F.r where
  M:=fun i=>(Row.donor T F i).M
  d:=fun i=>(Row.donor T F i).d
  ng:=fun i=>(Row.donor T F i).groups.size
  k:=fun i j=>(Row.packet T F i j).k
  q:=fun i j=>(Row.packet T F i j).q
  sendA:=fun i _=>shift i F.s
  sendB:=fun i _=>shift i (F.s+1)
  bits:=fun i j=>(Row.packet T F i j).mask

def Row.seatNat (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (g : Fin F.a) (h : (Row.raw T F).Group)
    (u : Fin ((Row.raw T F).groupSize h)) : ℕ :=
  if (Row.raw T F).sendA h.1 h.2=g then
    (Row.packet T F h.1 h.2).seatA[u.val]!
  else (Row.packet T F h.1 h.2).seatB[u.val]!

/-- Exact per-packet injection and per-seat actual load, and the same
genuine outside-count bound including unused exterior labels.
No sufficient spread estimate and no per-format rank input. -/
def Row.directSeatsOK (T : Array Donor) (F : ScalarPacketTable2039.Row) : Prop :=
  let D:=Row.raw T F
  ∀g:Fin F.a,
    D.M g+D.M (prev g)≤F.c ∧
    (∀i,D.K g≤D.M i) ∧
    (∀h:D.Active g,D.groupSize h.val≤D.ell F.c g) ∧
    (∀h:D.Active g,∀u,D.arms g h.val u≤F.maxArm[g.val]!) ∧
    (∀h:D.Active g,∀u,Row.seatNat T F g h.val u<D.ell F.c g) ∧
    (∀h:D.Active g,∀u v,Row.seatNat T F g h.val u=Row.seatNat T F g h.val v→u=v) ∧
    (∀s:Fin (D.ell F.c g),
      (∑h:D.Active g,∑u:Fin (D.groupSize h.val),
        if Row.seatNat T F g h.val u=s.val then 1+D.arms g h.val u else 0)≤D.K g) ∧
    D.K g*D.ell F.c g≤F.r-D.M g-D.M (prev g)+
      ∑h:D.Active g,∑u,D.arms g h.val u

def Row.valid (T : Array Donor) (F : ScalarPacketTable2039.Row) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
    ∀j:Fin (Row.donor T F i).groups.size,
      let p:=Row.packet T F i j
      p.n=p.k+p.q ∧ p.seatA.size=p.n ∧ p.seatB.size=p.n) ∧
  (Row.raw T F).ownerOK ∧ Row.directSeatsOK T F

instance (T : Array Donor) (F : ScalarPacketTable2039.Row) :
    Decidable (Row.directSeatsOK T F) := by unfold Row.directSeatsOK;infer_instance
instance (T : Array Donor) (F : ScalarPacketTable2039.Row) :
    Decidable (Row.valid T F) := by unfold Row.valid;infer_instance

def Row.check (T : Array Donor) (F : ScalarPacketTable2039.Row) : Bool :=
  decide (Row.valid T F)
theorem Row.check_sound (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (ok : Row.check T F=true) : Row.valid T F :=
  of_decide_eq_true ok

#print axioms Row.check_sound
end RectangularH3.FA2039S.ScalarPacketTable2039.DirectTable
