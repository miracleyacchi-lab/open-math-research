import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow006 (i:Fin 6) : Fin 81:=⟨6+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth006 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow006 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth006
theorem radialRowPhysical006 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow006 i))=radialRightPack[(R5ActualR192PureRadialChunkRow006 i).val]! := by decide +kernel
#print axioms radialRowPhysical006
theorem radialPivotNat006 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow006 i) j := by decide +kernel
#print axioms radialPivotNat006
theorem radialKernelPivotNat006 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow006 i) j := by decide +kernel
#print axioms radialKernelPivotNat006
theorem radialKernelFreeNat006 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow006 i) j := by decide +kernel
#print axioms radialKernelFreeNat006
end FACombo.R5.R5ActualR1922039

