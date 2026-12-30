import FAV24ScalarFastSeatsV32039
import FAV24ScalarGroupTableV22039

namespace RectangularH3.FA2039S.ScalarPacketTable2039

/-- Fast conservative aggregate arithmetic checker; soundness goes
through the exact original Row.valid on the same raw donor data. -/
def Row.fastCheck (T : Array Donor) (F : Row) : Bool :=
  decide (F.fastValid T)
theorem Row.fastCheck_sound (T : Array Donor) (F : Row)
    (h : F.fastCheck T=true) : F.valid T :=
  F.fastValid_sound T (of_decide_eq_true h)

namespace GroupTable
/-- Same fast aggregate check for arbitrary explicit two-color group
records, including signed Hall plans. Original group-size and color
offset validation remains literal. -/
def Row.fastValid (T : Array Donor) (F : ScalarPacketTable2039.Row) : Prop :=
  F.ownerIndex.size=F.a ∧ F.maxArm.size=F.a ∧
  (∀i:Fin F.a,F.ownerIndex[i.val]!<T.size ∧
    ∀j:Fin (Row.donor T F i).groups.size,
      let u:=Row.packet T F i j
      u.n=u.k+u.q ∧ u.colorA<3 ∧ u.colorB<3) ∧
  (Row.raw T F).ownerOK ∧ (Row.raw T F).fastSeatsOK F.c (fun g=>F.maxArm[g.val]!)

instance (T : Array Donor) (F : ScalarPacketTable2039.Row) :
    Decidable (Row.fastValid T F) := by unfold Row.fastValid;infer_instance

theorem Row.fastValid_sound (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (h : Row.fastValid T F) : Row.valid T F := by
  obtain ⟨a,b,c,d,e⟩:=h
  exact ⟨a,b,c,d,(Row.raw T F).fastSeats_sound d _ _ e⟩

def Row.fastCheck (T : Array Donor) (F : ScalarPacketTable2039.Row) : Bool :=
  decide (Row.fastValid T F)
theorem Row.fastCheck_sound (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (h : Row.fastCheck T F=true) : Row.valid T F :=
  Row.fastValid_sound T F (of_decide_eq_true h)
#print axioms Row.fastCheck_sound
end GroupTable
#print axioms Row.fastCheck_sound
end RectangularH3.FA2039S.ScalarPacketTable2039
