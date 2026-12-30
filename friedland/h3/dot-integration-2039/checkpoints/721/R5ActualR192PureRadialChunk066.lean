import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow066 (i:Fin 6) : Fin 81:=⟨66+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth066 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow066 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth066
theorem radialRowPhysical066 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow066 i))=radialRightPack[(R5ActualR192PureRadialChunkRow066 i).val]! := by decide +kernel
#print axioms radialRowPhysical066
theorem radialPivotNat066 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow066 i) j := by decide +kernel
#print axioms radialPivotNat066
theorem radialKernelPivotNat066 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow066 i) j := by decide +kernel
#print axioms radialKernelPivotNat066
theorem radialKernelFreeNat066 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow066 i) j := by decide +kernel
#print axioms radialKernelFreeNat066
end FACombo.R5.R5ActualR1922039

