import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row42 (i:Fin 6) : Fin 66:=⟨42+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth42 : ∀i:Fin 6,radialRightPack[(row42 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical42 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row42 i))=radialRightPack[(row42 i).val]! := by decide +kernel
theorem pivotCheck42 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row42 i) j := by decide +kernel
theorem kernelPivotCheck42 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row42 i) j := by decide +kernel
theorem kernelFreeCheck42 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row42 i) j := by decide +kernel
#print axioms rowWidth42
#print axioms rowPhysical42
#print axioms pivotCheck42
#print axioms kernelPivotCheck42
#print axioms kernelFreeCheck42
end FACombo.R5.R5ActualR2072039

