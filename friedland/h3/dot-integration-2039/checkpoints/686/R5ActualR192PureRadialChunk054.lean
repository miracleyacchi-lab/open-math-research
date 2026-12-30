import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow054 (i:Fin 6) : Fin 81:=⟨54+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth054 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow054 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth054
theorem radialRowPhysical054 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow054 i))=radialRightPack[(R5ActualR192PureRadialChunkRow054 i).val]! := by decide +kernel
#print axioms radialRowPhysical054
theorem radialPivotNat054 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow054 i) j := by decide +kernel
#print axioms radialPivotNat054
theorem radialKernelPivotNat054 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow054 i) j := by decide +kernel
#print axioms radialKernelPivotNat054
theorem radialKernelFreeNat054 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow054 i) j := by decide +kernel
#print axioms radialKernelFreeNat054
end FACombo.R5.R5ActualR1922039

