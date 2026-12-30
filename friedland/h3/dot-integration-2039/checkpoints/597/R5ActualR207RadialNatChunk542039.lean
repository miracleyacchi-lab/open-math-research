import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row54 (i:Fin 6):Fin 66:=⟨54+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth54 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row54 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical54 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row54 i))=R5Packedr207_radialRREF2039.data.right[(row54 i).val]! := by decide +kernel
theorem pivotCheck54 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row54 i) j := by decide +kernel
theorem kernelPivotCheck54 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row54 i) j := by decide +kernel
theorem kernelFreeCheck54 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row54 i) j := by decide +kernel
#print axioms rowWidth54
#print axioms rowPhysical54
#print axioms pivotCheck54
#print axioms kernelPivotCheck54
#print axioms kernelFreeCheck54
end
end R5ActualR2072039
end FACombo.R5

