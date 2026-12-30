import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row36 (i:Fin 6):Fin 66:=⟨36+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth36 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row36 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical36 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row36 i))=R5Packedr207_radialRREF2039.data.right[(row36 i).val]! := by decide +kernel
theorem pivotCheck36 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row36 i) j := by decide +kernel
theorem kernelPivotCheck36 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row36 i) j := by decide +kernel
theorem kernelFreeCheck36 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row36 i) j := by decide +kernel
#print axioms rowWidth36
#print axioms rowPhysical36
#print axioms pivotCheck36
#print axioms kernelPivotCheck36
#print axioms kernelFreeCheck36
end
end R5ActualR2072039
end FACombo.R5

