import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row30 (i:Fin 6):Fin 66:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth30 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row30 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical30 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row30 i))=R5Packedr207_radialRREF2039.data.right[(row30 i).val]! := by decide +kernel
theorem pivotCheck30 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row30 i) j := by decide +kernel
theorem kernelPivotCheck30 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row30 i) j := by decide +kernel
theorem kernelFreeCheck30 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row30 i) j := by decide +kernel
#print axioms rowWidth30
#print axioms rowPhysical30
#print axioms pivotCheck30
#print axioms kernelPivotCheck30
#print axioms kernelFreeCheck30
end
end R5ActualR2072039
end FACombo.R5

