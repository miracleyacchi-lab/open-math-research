import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row00 (i:Fin 6) : Fin 66:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth00 : ∀i:Fin 6,radialRightPack[(row00 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical00 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row00 i))=radialRightPack[(row00 i).val]! := by decide +kernel
theorem pivotCheck00 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row00 i) j := by decide +kernel
theorem kernelPivotCheck00 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row00 i) j := by decide +kernel
theorem kernelFreeCheck00 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row00 i) j := by decide +kernel
#print axioms rowWidth00
#print axioms rowPhysical00
#print axioms pivotCheck00
#print axioms kernelPivotCheck00
#print axioms kernelFreeCheck00
end FACombo.R5.R5ActualR2072039

