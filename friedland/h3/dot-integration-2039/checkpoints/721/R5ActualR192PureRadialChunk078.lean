import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow078 (i:Fin 3) : Fin 81:=⟨78+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth078 : ∀i:Fin 3, radialRightPack[(R5ActualR192PureRadialChunkRow078 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth078
theorem radialRowPhysical078 : ∀i:Fin 3, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow078 i))=radialRightPack[(R5ActualR192PureRadialChunkRow078 i).val]! := by decide +kernel
#print axioms radialRowPhysical078
theorem radialPivotNat078 : ∀i:Fin 3, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow078 i) j := by decide +kernel
#print axioms radialPivotNat078
theorem radialKernelPivotNat078 : ∀i:Fin 3, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow078 i) j := by decide +kernel
#print axioms radialKernelPivotNat078
theorem radialKernelFreeNat078 : ∀i:Fin 3, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow078 i) j := by decide +kernel
#print axioms radialKernelFreeNat078
end FACombo.R5.R5ActualR1922039

