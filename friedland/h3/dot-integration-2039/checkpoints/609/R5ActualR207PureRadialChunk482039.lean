import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row48 (i:Fin 6) : Fin 66:=⟨48+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth48 : ∀i:Fin 6,radialRightPack[(row48 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical48 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row48 i))=radialRightPack[(row48 i).val]! := by decide +kernel
theorem pivotCheck48 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row48 i) j := by decide +kernel
theorem kernelPivotCheck48 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row48 i) j := by decide +kernel
theorem kernelFreeCheck48 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row48 i) j := by decide +kernel
#print axioms rowWidth48
#print axioms rowPhysical48
#print axioms pivotCheck48
#print axioms kernelPivotCheck48
#print axioms kernelFreeCheck48
end FACombo.R5.R5ActualR2072039

