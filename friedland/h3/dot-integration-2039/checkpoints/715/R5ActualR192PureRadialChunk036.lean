import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow036 (i:Fin 6) : Fin 81:=⟨36+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth036 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow036 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth036
theorem radialRowPhysical036 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow036 i))=radialRightPack[(R5ActualR192PureRadialChunkRow036 i).val]! := by decide +kernel
#print axioms radialRowPhysical036
theorem radialPivotNat036 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow036 i) j := by decide +kernel
#print axioms radialPivotNat036
theorem radialKernelPivotNat036 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow036 i) j := by decide +kernel
#print axioms radialKernelPivotNat036
theorem radialKernelFreeNat036 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow036 i) j := by decide +kernel
#print axioms radialKernelFreeNat036
end FACombo.R5.R5ActualR1922039

