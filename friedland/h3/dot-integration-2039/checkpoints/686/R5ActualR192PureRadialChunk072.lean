import R5ActualR192PureRadialData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192PureRadialChunkRow072 (i:Fin 6) : Fin 81:=⟨72+i.val,by have h:=i.isLt;omega⟩
theorem radialRowWidth072 : ∀i:Fin 6, radialRightPack[(R5ActualR192PureRadialChunkRow072 i).val]!<1009^162 := by decide +kernel
#print axioms radialRowWidth072
theorem radialRowPhysical072 : ∀i:Fin 6, pureEncode192 1009 162 (radialNat (R5ActualR192PureRadialChunkRow072 i))=radialRightPack[(R5ActualR192PureRadialChunkRow072 i).val]! := by decide +kernel
#print axioms radialRowPhysical072
theorem radialPivotNat072 : ∀i:Fin 6, ∀j:Fin 81,rawPivot (R5ActualR192PureRadialChunkRow072 i) j := by decide +kernel
#print axioms radialPivotNat072
theorem radialKernelPivotNat072 : ∀i:Fin 6, ∀j:Fin 81,rawKernelPivot (R5ActualR192PureRadialChunkRow072 i) j := by decide +kernel
#print axioms radialKernelPivotNat072
theorem radialKernelFreeNat072 : ∀i:Fin 6, ∀j:Fin 81,rawKernelFree (R5ActualR192PureRadialChunkRow072 i) j := by decide +kernel
#print axioms radialKernelFreeNat072
end FACombo.R5.R5ActualR1922039

