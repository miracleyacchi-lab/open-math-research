import R5ActualR207PureRadialData2039
namespace FACombo.R5.R5ActualR2072039
def row60 (i:Fin 6) : Fin 66:=⟨60+i.val,by have h:=i.isLt;omega⟩
theorem rowWidth60 : ∀i:Fin 6,radialRightPack[(row60 i).val]!<1000003^132 := by decide +kernel
theorem rowPhysical60 : ∀i:Fin 6,pureEncode207 1000003 132 (radialNat (row60 i))=radialRightPack[(row60 i).val]! := by decide +kernel
theorem pivotCheck60 : ∀i:Fin 6,∀j:Fin 66,rawPivot (row60 i) j := by decide +kernel
theorem kernelPivotCheck60 : ∀i:Fin 6,∀j:Fin 66,rawKernelPivot (row60 i) j := by decide +kernel
theorem kernelFreeCheck60 : ∀i:Fin 6,∀j:Fin 66,rawKernelFree (row60 i) j := by decide +kernel
#print axioms rowWidth60
#print axioms rowPhysical60
#print axioms pivotCheck60
#print axioms kernelPivotCheck60
#print axioms kernelFreeCheck60
end FACombo.R5.R5ActualR2072039

