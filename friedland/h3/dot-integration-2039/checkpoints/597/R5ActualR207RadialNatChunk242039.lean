import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row24 (i:Fin 6):Fin 66:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth24 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row24 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical24 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row24 i))=R5Packedr207_radialRREF2039.data.right[(row24 i).val]! := by decide +kernel
theorem pivotCheck24 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row24 i) j := by decide +kernel
theorem kernelPivotCheck24 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row24 i) j := by decide +kernel
theorem kernelFreeCheck24 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row24 i) j := by decide +kernel
#print axioms rowWidth24
#print axioms rowPhysical24
#print axioms pivotCheck24
#print axioms kernelPivotCheck24
#print axioms kernelFreeCheck24
end
end R5ActualR2072039
end FACombo.R5

