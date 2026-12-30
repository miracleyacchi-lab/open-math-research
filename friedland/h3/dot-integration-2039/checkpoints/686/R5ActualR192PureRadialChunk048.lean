import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow048 (i:Fin 6) : Fin 81:=⟨48+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth048 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow048 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth048
theorem radialRowPhysical048 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow048 i))=radialRightPack[(R5ActualR192PureRadialChunkRow048 i).val]! := by decide +kernel
#print axioms radialRowPhysical048
theorem radialPivotNat048 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow048 i) j := by decide +kernel
#print axioms radialPivotNat048
theorem radialKernelPivotNat048 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow048 i) j := by decide +kernel
#print axioms radialKernelPivotNat048
theorem radialKernelFreeNat048 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow048 i) j := by decide +kernel
#print axioms radialKernelFreeNat048
end FACombo.R5.R5ActualR1922039

