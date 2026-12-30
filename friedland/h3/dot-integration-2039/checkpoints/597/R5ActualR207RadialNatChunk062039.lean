import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row06 (i:Fin 6):Fin 66:=⟨6+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth06 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row06 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical06 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row06 i))=R5Packedr207_radialRREF2039.data.right[(row06 i).val]! := by decide +kernel
theorem pivotCheck06 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row06 i) j := by decide +kernel
theorem kernelPivotCheck06 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row06 i) j := by decide +kernel
theorem kernelFreeCheck06 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row06 i) j := by decide +kernel
#print axioms rowWidth06
#print axioms rowPhysical06
#print axioms pivotCheck06
#print axioms kernelPivotCheck06
#print axioms kernelFreeCheck06
end
end R5ActualR2072039
end FACombo.R5

