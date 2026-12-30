import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow000 (i:Fin 6) : Fin 81:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth000 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow000 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth000
theorem radialRowPhysical000 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow000 i))=radialRightPack[(R5ActualR192PureRadialChunkRow000 i).val]! := by decide +kernel
#print axioms radialRowPhysical000
theorem radialPivotNat000 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow000 i) j := by decide +kernel
#print axioms radialPivotNat000
theorem radialKernelPivotNat000 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow000 i) j := by decide +kernel
#print axioms radialKernelPivotNat000
theorem radialKernelFreeNat000 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow000 i) j := by decide +kernel
#print axioms radialKernelFreeNat000
end FACombo.R5.R5ActualR1922039

