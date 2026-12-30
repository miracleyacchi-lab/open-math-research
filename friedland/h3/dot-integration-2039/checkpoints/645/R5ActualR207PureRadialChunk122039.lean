import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row12 (i:Fin 6) : Fin 66:=⟨12+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth12 : ∀i:Fin 6,radialRightPack[(row12 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical12 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row12 i))=radialRightPack[(row12 i).val]! := by decide +kernel
theorem pivotCheck12 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row12 i) j := by decide +kernel
theorem kernelPivotCheck12 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row12 i) j := by decide +kernel
theorem kernelFreeCheck12 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row12 i) j := by decide +kernel
#print axioms rowWidth12
#print axioms rowPhysical12
#print axioms pivotCheck12
#print axioms kernelPivotCheck12
#print axioms kernelFreeCheck12
end FACombo.R5.R5ActualR2072039

