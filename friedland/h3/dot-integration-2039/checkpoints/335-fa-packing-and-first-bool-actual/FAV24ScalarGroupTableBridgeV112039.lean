import FAV24ScalarGroupTableV22039
import FAV24ScalarPacketTableBridgeV112039
namespace RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable
noncomputable section
theorem grid_of_group_row (T : Array Donor) (F : ScalarPacketTable2039.Row)
    (ok : Row.valid T F) : GridSpan F.a F.b F.c F.r := by
  obtain ⟨_,_,_,owner,seat⟩ := ok
  let D := Row.raw T F
  exact D.toRaw.grid_of_raw_data F.c (fun g=>F.maxArm[g.val]!) (D.toRawOwner owner)
    (D.toRawSeats F.c _ owner seat)
end
#print axioms grid_of_group_row
end RectangularH3.FA2039S.ScalarPacketTable2039.GroupTable
