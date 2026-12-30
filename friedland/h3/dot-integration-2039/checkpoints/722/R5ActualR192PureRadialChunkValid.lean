import R5ActualR192PureRadialChunk000
import R5ActualR192PureRadialChunk006
import R5ActualR192PureRadialChunk012
import R5ActualR192PureRadialChunk018
import R5ActualR192PureRadialChunk024
import R5ActualR192PureRadialChunk030
import R5ActualR192PureRadialChunk036
import R5ActualR192PureRadialChunk042
import R5ActualR192PureRadialChunk048
import R5ActualR192PureRadialChunk054
import R5ActualR192PureRadialChunk060
import R5ActualR192PureRadialChunk066
import R5ActualR192PureRadialChunk072
import R5ActualR192PureRadialChunk078
namespace FACombo.R5.R5ActualR1922039
theorem radialRowWidth : ∀i:Fin 81, radialRightPack[i.val]!<1009^162 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192PureRadialChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow000,j];omega)
    simpa only [he] using radialRowWidth000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192PureRadialChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow006,j];omega)
    simpa only [he] using radialRowWidth006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192PureRadialChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow012,j];omega)
    simpa only [he] using radialRowWidth012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192PureRadialChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow018,j];omega)
    simpa only [he] using radialRowWidth018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192PureRadialChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow024,j];omega)
    simpa only [he] using radialRowWidth024 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:R5ActualR192PureRadialChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow030,j];omega)
    simpa only [he] using radialRowWidth030 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:R5ActualR192PureRadialChunkRow036 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow036,j];omega)
    simpa only [he] using radialRowWidth036 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:R5ActualR192PureRadialChunkRow042 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow042,j];omega)
    simpa only [he] using radialRowWidth042 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:R5ActualR192PureRadialChunkRow048 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow048,j];omega)
    simpa only [he] using radialRowWidth048 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:R5ActualR192PureRadialChunkRow054 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow054,j];omega)
    simpa only [he] using radialRowWidth054 j
  by_cases hr:i.val<66
  · let j:Fin 6:=⟨i.val-60,by omega⟩
    have he:R5ActualR192PureRadialChunkRow060 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow060,j];omega)
    simpa only [he] using radialRowWidth060 j
  by_cases hr:i.val<72
  · let j:Fin 6:=⟨i.val-66,by omega⟩
    have he:R5ActualR192PureRadialChunkRow066 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow066,j];omega)
    simpa only [he] using radialRowWidth066 j
  by_cases hr:i.val<78
  · let j:Fin 6:=⟨i.val-72,by omega⟩
    have he:R5ActualR192PureRadialChunkRow072 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow072,j];omega)
    simpa only [he] using radialRowWidth072 j
  let j:Fin 3:=⟨i.val-78,by have h:=i.isLt;omega⟩
  have he:R5ActualR192PureRadialChunkRow078 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow078,j];omega)
  simpa only [he] using radialRowWidth078 j
#print axioms radialRowWidth
theorem radialRowPhysical : ∀i:Fin 81, pureEncode192 1009 162 (radialNat i)=radialRightPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192PureRadialChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow000,j];omega)
    simpa only [he] using radialRowPhysical000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192PureRadialChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow006,j];omega)
    simpa only [he] using radialRowPhysical006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192PureRadialChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow012,j];omega)
    simpa only [he] using radialRowPhysical012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192PureRadialChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow018,j];omega)
    simpa only [he] using radialRowPhysical018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192PureRadialChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow024,j];omega)
    simpa only [he] using radialRowPhysical024 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:R5ActualR192PureRadialChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow030,j];omega)
    simpa only [he] using radialRowPhysical030 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:R5ActualR192PureRadialChunkRow036 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow036,j];omega)
    simpa only [he] using radialRowPhysical036 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:R5ActualR192PureRadialChunkRow042 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow042,j];omega)
    simpa only [he] using radialRowPhysical042 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:R5ActualR192PureRadialChunkRow048 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow048,j];omega)
    simpa only [he] using radialRowPhysical048 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:R5ActualR192PureRadialChunkRow054 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow054,j];omega)
    simpa only [he] using radialRowPhysical054 j
  by_cases hr:i.val<66
  · let j:Fin 6:=⟨i.val-60,by omega⟩
    have he:R5ActualR192PureRadialChunkRow060 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow060,j];omega)
    simpa only [he] using radialRowPhysical060 j
  by_cases hr:i.val<72
  · let j:Fin 6:=⟨i.val-66,by omega⟩
    have he:R5ActualR192PureRadialChunkRow066 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow066,j];omega)
    simpa only [he] using radialRowPhysical066 j
  by_cases hr:i.val<78
  · let j:Fin 6:=⟨i.val-72,by omega⟩
    have he:R5ActualR192PureRadialChunkRow072 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow072,j];omega)
    simpa only [he] using radialRowPhysical072 j
  let j:Fin 3:=⟨i.val-78,by have h:=i.isLt;omega⟩
  have he:R5ActualR192PureRadialChunkRow078 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow078,j];omega)
  simpa only [he] using radialRowPhysical078 j
#print axioms radialRowPhysical
theorem radialPivotNat : ∀i:Fin 81, ∀j:Fin 81,rawPivot i j := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192PureRadialChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow000,j];omega)
    simpa only [he] using radialPivotNat000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192PureRadialChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow006,j];omega)
    simpa only [he] using radialPivotNat006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192PureRadialChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow012,j];omega)
    simpa only [he] using radialPivotNat012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192PureRadialChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow018,j];omega)
    simpa only [he] using radialPivotNat018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192PureRadialChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow024,j];omega)
    simpa only [he] using radialPivotNat024 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:R5ActualR192PureRadialChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow030,j];omega)
    simpa only [he] using radialPivotNat030 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:R5ActualR192PureRadialChunkRow036 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow036,j];omega)
    simpa only [he] using radialPivotNat036 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:R5ActualR192PureRadialChunkRow042 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow042,j];omega)
    simpa only [he] using radialPivotNat042 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:R5ActualR192PureRadialChunkRow048 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow048,j];omega)
    simpa only [he] using radialPivotNat048 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:R5ActualR192PureRadialChunkRow054 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow054,j];omega)
    simpa only [he] using radialPivotNat054 j
  by_cases hr:i.val<66
  · let j:Fin 6:=⟨i.val-60,by omega⟩
    have he:R5ActualR192PureRadialChunkRow060 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow060,j];omega)
    simpa only [he] using radialPivotNat060 j
  by_cases hr:i.val<72
  · let j:Fin 6:=⟨i.val-66,by omega⟩
    have he:R5ActualR192PureRadialChunkRow066 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow066,j];omega)
    simpa only [he] using radialPivotNat066 j
  by_cases hr:i.val<78
  · let j:Fin 6:=⟨i.val-72,by omega⟩
    have he:R5ActualR192PureRadialChunkRow072 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow072,j];omega)
    simpa only [he] using radialPivotNat072 j
  let j:Fin 3:=⟨i.val-78,by have h:=i.isLt;omega⟩
  have he:R5ActualR192PureRadialChunkRow078 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow078,j];omega)
  simpa only [he] using radialPivotNat078 j
#print axioms radialPivotNat
theorem radialKernelPivotNat : ∀i:Fin 81, ∀j:Fin 81,rawKernelPivot i j := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192PureRadialChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow000,j];omega)
    simpa only [he] using radialKernelPivotNat000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192PureRadialChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow006,j];omega)
    simpa only [he] using radialKernelPivotNat006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192PureRadialChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow012,j];omega)
    simpa only [he] using radialKernelPivotNat012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192PureRadialChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow018,j];omega)
    simpa only [he] using radialKernelPivotNat018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192PureRadialChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow024,j];omega)
    simpa only [he] using radialKernelPivotNat024 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:R5ActualR192PureRadialChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow030,j];omega)
    simpa only [he] using radialKernelPivotNat030 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:R5ActualR192PureRadialChunkRow036 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow036,j];omega)
    simpa only [he] using radialKernelPivotNat036 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:R5ActualR192PureRadialChunkRow042 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow042,j];omega)
    simpa only [he] using radialKernelPivotNat042 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:R5ActualR192PureRadialChunkRow048 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow048,j];omega)
    simpa only [he] using radialKernelPivotNat048 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:R5ActualR192PureRadialChunkRow054 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow054,j];omega)
    simpa only [he] using radialKernelPivotNat054 j
  by_cases hr:i.val<66
  · let j:Fin 6:=⟨i.val-60,by omega⟩
    have he:R5ActualR192PureRadialChunkRow060 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow060,j];omega)
    simpa only [he] using radialKernelPivotNat060 j
  by_cases hr:i.val<72
  · let j:Fin 6:=⟨i.val-66,by omega⟩
    have he:R5ActualR192PureRadialChunkRow066 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow066,j];omega)
    simpa only [he] using radialKernelPivotNat066 j
  by_cases hr:i.val<78
  · let j:Fin 6:=⟨i.val-72,by omega⟩
    have he:R5ActualR192PureRadialChunkRow072 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow072,j];omega)
    simpa only [he] using radialKernelPivotNat072 j
  let j:Fin 3:=⟨i.val-78,by have h:=i.isLt;omega⟩
  have he:R5ActualR192PureRadialChunkRow078 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow078,j];omega)
  simpa only [he] using radialKernelPivotNat078 j
#print axioms radialKernelPivotNat
theorem radialKernelFreeNat : ∀i:Fin 81, ∀j:Fin 81,rawKernelFree i j := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192PureRadialChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow000,j];omega)
    simpa only [he] using radialKernelFreeNat000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192PureRadialChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow006,j];omega)
    simpa only [he] using radialKernelFreeNat006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192PureRadialChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow012,j];omega)
    simpa only [he] using radialKernelFreeNat012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192PureRadialChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow018,j];omega)
    simpa only [he] using radialKernelFreeNat018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192PureRadialChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow024,j];omega)
    simpa only [he] using radialKernelFreeNat024 j
  by_cases hr:i.val<36
  · let j:Fin 6:=⟨i.val-30,by omega⟩
    have he:R5ActualR192PureRadialChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow030,j];omega)
    simpa only [he] using radialKernelFreeNat030 j
  by_cases hr:i.val<42
  · let j:Fin 6:=⟨i.val-36,by omega⟩
    have he:R5ActualR192PureRadialChunkRow036 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow036,j];omega)
    simpa only [he] using radialKernelFreeNat036 j
  by_cases hr:i.val<48
  · let j:Fin 6:=⟨i.val-42,by omega⟩
    have he:R5ActualR192PureRadialChunkRow042 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow042,j];omega)
    simpa only [he] using radialKernelFreeNat042 j
  by_cases hr:i.val<54
  · let j:Fin 6:=⟨i.val-48,by omega⟩
    have he:R5ActualR192PureRadialChunkRow048 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow048,j];omega)
    simpa only [he] using radialKernelFreeNat048 j
  by_cases hr:i.val<60
  · let j:Fin 6:=⟨i.val-54,by omega⟩
    have he:R5ActualR192PureRadialChunkRow054 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow054,j];omega)
    simpa only [he] using radialKernelFreeNat054 j
  by_cases hr:i.val<66
  · let j:Fin 6:=⟨i.val-60,by omega⟩
    have he:R5ActualR192PureRadialChunkRow060 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow060,j];omega)
    simpa only [he] using radialKernelFreeNat060 j
  by_cases hr:i.val<72
  · let j:Fin 6:=⟨i.val-66,by omega⟩
    have he:R5ActualR192PureRadialChunkRow066 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow066,j];omega)
    simpa only [he] using radialKernelFreeNat066 j
  by_cases hr:i.val<78
  · let j:Fin 6:=⟨i.val-72,by omega⟩
    have he:R5ActualR192PureRadialChunkRow072 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow072,j];omega)
    simpa only [he] using radialKernelFreeNat072 j
  let j:Fin 3:=⟨i.val-78,by have h:=i.isLt;omega⟩
  have he:R5ActualR192PureRadialChunkRow078 j=i:=Fin.ext (by dsimp [R5ActualR192PureRadialChunkRow078,j];omega)
  simpa only [he] using radialKernelFreeNat078 j
#print axioms radialKernelFreeNat
end FACombo.R5.R5ActualR1922039

