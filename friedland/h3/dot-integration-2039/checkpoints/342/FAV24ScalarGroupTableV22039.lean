import FAV24ScalarPacketTableV22039

namespace RectangularH3.FA2039S
namespace ScalarPacketTable2039
namespace GroupTable

/-- Existing 76 original h=3 receiver plans whose every actual packet
uses at most two colors. The two destinations may coincide and may be
nonconsecutive; both are the original receiver offsets. -/
structure Packet where
  n : ℕ
  k : ℕ
  q : ℕ
  mask : ℕ
  colorA : ℕ
  colorB : ℕ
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
  sendA:=fun i j=>shift i (F.s+(Row.packet T F i j).colorA)
  sendB:=fun i j=>shift i (F.s+(Row.packet T F i j).colorB)
  bits:=fun i j=>(Row.packet T F i j).mask

def Row.valid (T : Array Donor) (F : ScalarPacketTable2039.Row) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
    ∀j:Fin (Row.donor T F i).groups.size,
      let u:=Row.packet T F i j
      u.n=u.k+u.q ∧ u.colorA<3 ∧ u.colorB<3) ∧
  (Row.raw T F).ownerOK ∧ (Row.raw T F).seatsOK F.c (fun g=>F.maxArm[g.val]!)

instance (T : Array Donor) (F : ScalarPacketTable2039.Row) :
    Decidable (Row.valid T F) := by unfold Row.valid;infer_instance

def Row.check (T : Array Donor) (F : ScalarPacketTable2039.Row) : Bool :=
  decide (Row.valid T F)
theorem Row.check_sound (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (ok : Row.check T F=true) : Row.valid T F :=
  of_decide_eq_true ok


#print axioms Row.valid
#print axioms Row.check_sound
end GroupTable
end ScalarPacketTable2039
end RectangularH3.FA2039S
