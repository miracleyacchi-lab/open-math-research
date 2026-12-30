import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row30 (i:Fin 6) : Fin 66:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth30 : ∀i:Fin 6,radialRightPack[(row30 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical30 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row30 i))=radialRightPack[(row30 i).val]! := by decide +kernel
theorem pivotCheck30 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row30 i) j := by decide +kernel
theorem kernelPivotCheck30 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row30 i) j := by decide +kernel
theorem kernelFreeCheck30 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row30 i) j := by decide +kernel
#print axioms rowWidth30
#print axioms rowPhysical30
#print axioms pivotCheck30
#print axioms kernelPivotCheck30
#print axioms kernelFreeCheck30
end FACombo.R5.R5ActualR2072039

