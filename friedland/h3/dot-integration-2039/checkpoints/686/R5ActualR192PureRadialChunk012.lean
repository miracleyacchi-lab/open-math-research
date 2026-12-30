import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow012 (i:Fin 6) : Fin 81:=⟨12+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth012 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow012 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth012
theorem radialRowPhysical012 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow012 i))=radialRightPack[(R5ActualR192PureRadialChunkRow012 i).val]! := by decide +kernel
#print axioms radialRowPhysical012
theorem radialPivotNat012 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow012 i) j := by decide +kernel
#print axioms radialPivotNat012
theorem radialKernelPivotNat012 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow012 i) j := by decide +kernel
#print axioms radialKernelPivotNat012
theorem radialKernelFreeNat012 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow012 i) j := by decide +kernel
#print axioms radialKernelFreeNat012
end FACombo.R5.R5ActualR1922039

