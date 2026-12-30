import R5ActualR207PureRadialChunk002039
import R5ActualR207PureRadialChunk062039
import R5ActualR207PureRadialChunk122039
import R5ActualR207PureRadialChunk182039
import R5ActualR207PureRadialChunk242039
import R5ActualR207PureRadialChunk302039
import R5ActualR207PureRadialChunk362039
import R5ActualR207PureRadialChunk422039
import R5ActualR207PureRadialChunk482039
import R5ActualR207PureRadialChunk542039
import R5ActualR207PureRadialChunk602039
namespace FACombo.R5.R5ActualR2072039
theorem radialRowWidth : ∀i:Fin 66,radialRightPack[i.val]!<1000003^132 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:row00 j=i:=Fin.ext (by dsimp [row00,j];omega)
    simpa only [he] using rowWidth00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:row06 j=i:=Fin.ext (by dsimp [row06,j];omega)
    simpa only [he] using rowWidth06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:row12 j=i:=Fin.ext (by dsimp [row12,j];omega)
    simpa only [he] using rowWidth12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:row18 j=i:=Fin.ext (by dsimp [row18,j];omega)
    simpa only [he] using rowWidth18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:row24 j=i:=Fin.ext (by dsimp [row24,j];omega)
    simpa only [he] using rowWidth24 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:row30 j=i:=Fin.ext (by dsimp [row30,j];omega)
    simpa only [he] using rowWidth30 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:row36 j=i:=Fin.ext (by dsimp [row36,j];omega)
    simpa only [he] using rowWidth36 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:row42 j=i:=Fin.ext (by dsimp [row42,j];omega)
    simpa only [he] using rowWidth42 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:row48 j=i:=Fin.ext (by dsimp [row48,j];omega)
    simpa only [he] using rowWidth48 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:row54 j=i:=Fin.ext (by dsimp [row54,j];omega)
    simpa only [he] using rowWidth54 j
  let j:Fin 6:=⟨i.val-60,by have h:=i.isLt;omega⟩
  have he:row60 j=i:=Fin.ext (by dsimp [row60,j];omega)
  simpa only [he] using rowWidth60 j
#print axioms radialRowWidth
theorem radialRowPhysical : ∀i:Fin 66,pureEncode207 1000003 132 (radialNat i)=radialRightPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:row00 j=i:=Fin.ext (by dsimp [row00,j];omega)
    simpa only [he] using rowPhysical00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:row06 j=i:=Fin.ext (by dsimp [row06,j];omega)
    simpa only [he] using rowPhysical06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:row12 j=i:=Fin.ext (by dsimp [row12,j];omega)
    simpa only [he] using rowPhysical12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:row18 j=i:=Fin.ext (by dsimp [row18,j];omega)
    simpa only [he] using rowPhysical18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:row24 j=i:=Fin.ext (by dsimp [row24,j];omega)
    simpa only [he] using rowPhysical24 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:row30 j=i:=Fin.ext (by dsimp [row30,j];omega)
    simpa only [he] using rowPhysical30 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:row36 j=i:=Fin.ext (by dsimp [row36,j];omega)
    simpa only [he] using rowPhysical36 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:row42 j=i:=Fin.ext (by dsimp [row42,j];omega)
    simpa only [he] using rowPhysical42 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:row48 j=i:=Fin.ext (by dsimp [row48,j];omega)
    simpa only [he] using rowPhysical48 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:row54 j=i:=Fin.ext (by dsimp [row54,j];omega)
    simpa only [he] using rowPhysical54 j
  let j:Fin 6:=⟨i.val-60,by have h:=i.isLt;omega⟩
  have he:row60 j=i:=Fin.ext (by dsimp [row60,j];omega)
  simpa only [he] using rowPhysical60 j
#print axioms radialRowPhysical
theorem radialPivotNat : ∀i j:Fin 66,rawPivot i j := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:row00 j=i:=Fin.ext (by dsimp [row00,j];omega)
    simpa only [he] using pivotCheck00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:row06 j=i:=Fin.ext (by dsimp [row06,j];omega)
    simpa only [he] using pivotCheck06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:row12 j=i:=Fin.ext (by dsimp [row12,j];omega)
    simpa only [he] using pivotCheck12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:row18 j=i:=Fin.ext (by dsimp [row18,j];omega)
    simpa only [he] using pivotCheck18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:row24 j=i:=Fin.ext (by dsimp [row24,j];omega)
    simpa only [he] using pivotCheck24 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:row30 j=i:=Fin.ext (by dsimp [row30,j];omega)
    simpa only [he] using pivotCheck30 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:row36 j=i:=Fin.ext (by dsimp [row36,j];omega)
    simpa only [he] using pivotCheck36 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:row42 j=i:=Fin.ext (by dsimp [row42,j];omega)
    simpa only [he] using pivotCheck42 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:row48 j=i:=Fin.ext (by dsimp [row48,j];omega)
    simpa only [he] using pivotCheck48 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:row54 j=i:=Fin.ext (by dsimp [row54,j];omega)
    simpa only [he] using pivotCheck54 j
  let j:Fin 6:=⟨i.val-60,by have h:=i.isLt;omega⟩
  have he:row60 j=i:=Fin.ext (by dsimp [row60,j];omega)
  simpa only [he] using pivotCheck60 j
#print axioms radialPivotNat
theorem radialKernelPivotNat : ∀i j:Fin 66,rawKernelPivot i j := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:row00 j=i:=Fin.ext (by dsimp [row00,j];omega)
    simpa only [he] using kernelPivotCheck00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:row06 j=i:=Fin.ext (by dsimp [row06,j];omega)
    simpa only [he] using kernelPivotCheck06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:row12 j=i:=Fin.ext (by dsimp [row12,j];omega)
    simpa only [he] using kernelPivotCheck12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:row18 j=i:=Fin.ext (by dsimp [row18,j];omega)
    simpa only [he] using kernelPivotCheck18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:row24 j=i:=Fin.ext (by dsimp [row24,j];omega)
    simpa only [he] using kernelPivotCheck24 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:row30 j=i:=Fin.ext (by dsimp [row30,j];omega)
    simpa only [he] using kernelPivotCheck30 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:row36 j=i:=Fin.ext (by dsimp [row36,j];omega)
    simpa only [he] using kernelPivotCheck36 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:row42 j=i:=Fin.ext (by dsimp [row42,j];omega)
    simpa only [he] using kernelPivotCheck42 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:row48 j=i:=Fin.ext (by dsimp [row48,j];omega)
    simpa only [he] using kernelPivotCheck48 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:row54 j=i:=Fin.ext (by dsimp [row54,j];omega)
    simpa only [he] using kernelPivotCheck54 j
  let j:Fin 6:=⟨i.val-60,by have h:=i.isLt;omega⟩
  have he:row60 j=i:=Fin.ext (by dsimp [row60,j];omega)
  simpa only [he] using kernelPivotCheck60 j
#print axioms radialKernelPivotNat
theorem radialKernelFreeNat : ∀i j:Fin 66,rawKernelFree i j := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:row00 j=i:=Fin.ext (by dsimp [row00,j];omega)
    simpa only [he] using kernelFreeCheck00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:row06 j=i:=Fin.ext (by dsimp [row06,j];omega)
    simpa only [he] using kernelFreeCheck06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:row12 j=i:=Fin.ext (by dsimp [row12,j];omega)
    simpa only [he] using kernelFreeCheck12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:row18 j=i:=Fin.ext (by dsimp [row18,j];omega)
    simpa only [he] using kernelFreeCheck18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:row24 j=i:=Fin.ext (by dsimp [row24,j];omega)
    simpa only [he] using kernelFreeCheck24 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:row30 j=i:=Fin.ext (by dsimp [row30,j];omega)
    simpa only [he] using kernelFreeCheck30 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:row36 j=i:=Fin.ext (by dsimp [row36,j];omega)
    simpa only [he] using kernelFreeCheck36 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:row42 j=i:=Fin.ext (by dsimp [row42,j];omega)
    simpa only [he] using kernelFreeCheck42 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:row48 j=i:=Fin.ext (by dsimp [row48,j];omega)
    simpa only [he] using kernelFreeCheck48 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:row54 j=i:=Fin.ext (by dsimp [row54,j];omega)
    simpa only [he] using kernelFreeCheck54 j
  let j:Fin 6:=⟨i.val-60,by have h:=i.isLt;omega⟩
  have he:row60 j=i:=Fin.ext (by dsimp [row60,j];omega)
  simpa only [he] using kernelFreeCheck60 j
#print axioms radialKernelFreeNat
end FACombo.R5.R5ActualR2072039

