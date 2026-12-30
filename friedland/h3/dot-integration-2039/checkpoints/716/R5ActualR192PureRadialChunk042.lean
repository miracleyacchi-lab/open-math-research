import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow042 (i:Fin 6) : Fin 81:=⟨42+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth042 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow042 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth042
theorem radialRowPhysical042 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow042 i))=radialRightPack[(R5ActualR192PureRadialChunkRow042 i).val]! := by decide +kernel
#print axioms radialRowPhysical042
theorem radialPivotNat042 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow042 i) j := by decide +kernel
#print axioms radialPivotNat042
theorem radialKernelPivotNat042 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow042 i) j := by decide +kernel
#print axioms radialKernelPivotNat042
theorem radialKernelFreeNat042 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow042 i) j := by decide +kernel
#print axioms radialKernelFreeNat042
end FACombo.R5.R5ActualR1922039

