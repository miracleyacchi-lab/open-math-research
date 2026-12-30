import R5ActualR207RadialNatDefs2039
open Matrix
open RectangularH3.FBOriginalV24
namespace FACombo.R5
namespace R5ActualR2072039
noncomputable section
local instance : Fact (Nat.Prime 1000003) := ⟨prime207⟩
def row42 (i:Fin 6):Fin 66:=⟨42+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth42 : ∀i:Fin 6,R5Packedr207_radialRREF2039.data.right[(row42 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical42 : ∀i:Fin 6,encodeActualRow2039 1000003 132 (radialNat (row42 i))=R5Packedr207_radialRREF2039.data.right[(row42 i).val]! := by decide +kernel
theorem pivotCheck42 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row42 i) j := by decide +kernel
theorem kernelPivotCheck42 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row42 i) j := by decide +kernel
theorem kernelFreeCheck42 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row42 i) j := by decide +kernel
#print axioms rowWidth42
#print axioms rowPhysical42
#print axioms pivotCheck42
#print axioms kernelPivotCheck42
#print axioms kernelFreeCheck42
end
end R5ActualR2072039
end FACombo.R5

