import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row00 (i:Fin 6):Fin 66:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth00 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row00 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical00 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row00 i))=R5Packedr207_radialRREF2039.data.right[(row00 i).val]! := by decide +kernel
theorem pivotCheck00 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row00 i) j := by decide +kernel
theorem kernelPivotCheck00 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row00 i) j := by decide +kernel
theorem kernelFreeCheck00 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row00 i) j := by decide +kernel
#print axioms rowWidth00
#print axioms rowPhysical00
#print axioms pivotCheck00
#print axioms kernelPivotCheck00
#print axioms kernelFreeCheck00
end
end R5ActualR2072039
end FACombo.R5

