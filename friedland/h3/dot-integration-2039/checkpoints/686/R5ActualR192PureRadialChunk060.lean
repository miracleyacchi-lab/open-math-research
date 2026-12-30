import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow060 (i:Fin 6) : Fin 81:=⟨60+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth060 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow060 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth060
theorem radialRowPhysical060 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow060 i))=radialRightPack[(R5ActualR192PureRadialChunkRow060 i).val]! := by decide +kernel
#print axioms radialRowPhysical060
theorem radialPivotNat060 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow060 i) j := by decide +kernel
#print axioms radialPivotNat060
theorem radialKernelPivotNat060 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow060 i) j := by decide +kernel
#print axioms radialKernelPivotNat060
theorem radialKernelFreeNat060 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow060 i) j := by decide +kernel
#print axioms radialKernelFreeNat060
end FACombo.R5.R5ActualR1922039

