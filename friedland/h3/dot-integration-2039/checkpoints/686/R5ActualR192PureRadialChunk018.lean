import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow018 (i:Fin 6) : Fin 81:=⟨18+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth018 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow018 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth018
theorem radialRowPhysical018 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow018 i))=radialRightPack[(R5ActualR192PureRadialChunkRow018 i).val]! := by decide +kernel
#print axioms radialRowPhysical018
theorem radialPivotNat018 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow018 i) j := by decide +kernel
#print axioms radialPivotNat018
theorem radialKernelPivotNat018 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow018 i) j := by decide +kernel
#print axioms radialKernelPivotNat018
theorem radialKernelFreeNat018 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow018 i) j := by decide +kernel
#print axioms radialKernelFreeNat018
end FACombo.R5.R5ActualR1922039

