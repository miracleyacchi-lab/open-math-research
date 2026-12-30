import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row24 (i:Fin 6) : Fin 66:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth24 : ∀i:Fin 6,radialRightPack[(row24 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical24 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row24 i))=radialRightPack[(row24 i).val]! := by decide +kernel
theorem pivotCheck24 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row24 i) j := by decide +kernel
theorem kernelPivotCheck24 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row24 i) j := by decide +kernel
theorem kernelFreeCheck24 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row24 i) j := by decide +kernel
#print axioms rowWidth24
#print axioms rowPhysical24
#print axioms pivotCheck24
#print axioms kernelPivotCheck24
#print axioms kernelFreeCheck24
end FACombo.R5.R5ActualR2072039

