import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow024 (i:Fin 6) : Fin 81:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth024 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow024 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth024
theorem radialRowPhysical024 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow024 i))=radialRightPack[(R5ActualR192PureRadialChunkRow024 i).val]! := by decide +kernel
#print axioms radialRowPhysical024
theorem radialPivotNat024 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow024 i) j := by decide +kernel
#print axioms radialPivotNat024
theorem radialKernelPivotNat024 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow024 i) j := by decide +kernel
#print axioms radialKernelPivotNat024
theorem radialKernelFreeNat024 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow024 i) j := by decide +kernel
#print axioms radialKernelFreeNat024
end FACombo.R5.R5ActualR1922039

