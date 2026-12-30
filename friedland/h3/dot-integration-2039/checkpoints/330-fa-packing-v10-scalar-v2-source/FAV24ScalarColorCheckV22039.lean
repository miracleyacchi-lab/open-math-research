import FAV24ScalarColorTableV22039
namespace RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
def Row.check (T : Array Donor) (F : ScalarPacketTable2039.Row) : Bool :=
  decide (Row.valid T F)
theorem Row.check_sound (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (h : Row.check T F=true) : Row.valid T F :=
  of_decide_eq_true h
#print axioms Row.check_sound
end RectangularH3.FA2039S.ScalarPacketTable2039.ColorTable
