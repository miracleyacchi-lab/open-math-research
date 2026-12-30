import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow030 (i:Fin 6) : Fin 81:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth030 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow030 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth030
theorem radialRowPhysical030 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow030 i))=radialRightPack[(R5ActualR192PureRadialChunkRow030 i).val]! := by decide +kernel
#print axioms radialRowPhysical030
theorem radialPivotNat030 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow030 i) j := by decide +kernel
#print axioms radialPivotNat030
theorem radialKernelPivotNat030 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow030 i) j := by decide +kernel
#print axioms radialKernelPivotNat030
theorem radialKernelFreeNat030 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow030 i) j := by decide +kernel
#print axioms radialKernelFreeNat030
end FACombo.R5.R5ActualR1922039

