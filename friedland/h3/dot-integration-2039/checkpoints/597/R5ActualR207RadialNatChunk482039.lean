import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row48 (i:Fin 6):Fin 66:=⟨48+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth48 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row48 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical48 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row48 i))=R5Packedr207_radialRREF2039.data.right[(row48 i).val]! := by decide +kernel
theorem pivotCheck48 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row48 i) j := by decide +kernel
theorem kernelPivotCheck48 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row48 i) j := by decide +kernel
theorem kernelFreeCheck48 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row48 i) j := by decide +kernel
#print axioms rowWidth48
#print axioms rowPhysical48
#print axioms pivotCheck48
#print axioms kernelPivotCheck48
#print axioms kernelFreeCheck48
end
end R5ActualR2072039
end FACombo.R5

