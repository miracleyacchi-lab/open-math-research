import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row18 (i:Fin 6) : Fin 66:=⟨18+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth18 : ∀i:Fin 6,radialRightPack[(row18 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical18 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row18 i))=radialRightPack[(row18 i).val]! := by decide +kernel
theorem pivotCheck18 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row18 i) j := by decide +kernel
theorem kernelPivotCheck18 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row18 i) j := by decide +kernel
theorem kernelFreeCheck18 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row18 i) j := by decide +kernel
#print axioms rowWidth18
#print axioms rowPhysical18
#print axioms pivotCheck18
#print axioms kernelPivotCheck18
#print axioms kernelFreeCheck18
end FACombo.R5.R5ActualR2072039

