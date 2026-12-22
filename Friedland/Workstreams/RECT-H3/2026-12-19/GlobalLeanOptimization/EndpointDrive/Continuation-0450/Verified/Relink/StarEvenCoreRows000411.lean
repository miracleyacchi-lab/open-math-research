import StarEvenCoreRows000411A0450
import StarEvenCoreRows000411B0450
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem rows_00 (i : Fin 48) : projCheck (r:=18) row X Y Z W Q ⟨0+i.val,by have := i.isLt;omega⟩=true := by
  have hu:=i.isLt
  by_cases hi : i.val<24
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) ⟨0+i.val,by omega⟩ 0 24 (by decide) (by change 0≤0+i.val;omega) (by change 0+i.val<0+24;omega) rows_00A
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) ⟨0+i.val,by omega⟩ 24 24 (by decide) (by change 24≤0+i.val;omega) (by change 0+i.val<24+24;omega) rows_00B

#print axioms rows_00
end RectangularH3.StarBlocks0338.EvenCore
