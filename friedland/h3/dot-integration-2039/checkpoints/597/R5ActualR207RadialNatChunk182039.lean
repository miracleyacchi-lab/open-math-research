import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row18 (i:Fin 6):Fin 66:=⟨18+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth18 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row18 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical18 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row18 i))=R5Packedr207_radialRREF2039.data.right[(row18 i).val]! := by decide +kernel
theorem pivotCheck18 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row18 i) j := by decide +kernel
theorem kernelPivotCheck18 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row18 i) j := by decide +kernel
theorem kernelFreeCheck18 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row18 i) j := by decide +kernel
#print axioms rowWidth18
#print axioms rowPhysical18
#print axioms pivotCheck18
#print axioms kernelPivotCheck18
#print axioms kernelFreeCheck18
end
end R5ActualR2072039
end FACombo.R5

