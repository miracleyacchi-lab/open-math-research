import StarEvenCoreRows000411A00450
import StarEvenCoreRows000411A10450
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_00A (i : Fin 24) : projCheck (r:=18) row X Y Z W Q ⟨0+i.val,by have := i.isLt;omega⟩=true := by
  have hu:=i.isLt
  by_cases hi : i.val<12
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) ⟨0+i.val,by omega⟩ 0 12 (by decide) (by change 0≤0+i.val;omega) (by change 0+i.val<0+12;omega) rows_00A0
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) ⟨0+i.val,by omega⟩ 12 12 (by decide) (by change 12≤0+i.val;omega) (by change 0+i.val<12+12;omega) rows_00A1

#print axioms rows_00A
end RectangularH3.StarBlocks0338.EvenCore
