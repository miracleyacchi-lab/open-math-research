import R5ActualR192Owner000PureChunk000
import R5ActualR192Owner000PureChunk006
import R5ActualR192Owner000PureChunk012
import R5ActualR192Owner000PureChunk018
import R5ActualR192Owner000PureChunk024
import R5ActualR192Owner000PureChunk030
namespace FACombo.R5.R5ActualR1922039
theorem Owner000PureWidth : ∀i:Fin 32, Owner000LeftPack[i.val]!<1009^162 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow000,j];omega)
    simpa only [he] using Owner000PureWidth000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow006,j];omega)
    simpa only [he] using Owner000PureWidth006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow012,j];omega)
    simpa only [he] using Owner000PureWidth012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow018,j];omega)
    simpa only [he] using Owner000PureWidth018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow024,j];omega)
    simpa only [he] using Owner000PureWidth024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:R5ActualR192Owner000PureChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow030,j];omega)
  simpa only [he] using Owner000PureWidth030 j
#print axioms Owner000PureWidth
theorem Owner000PureRead : ∀i:Fin 32, pureEncode192 1009 162 (Owner000Nat i)=Owner000LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow000 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow000,j];omega)
    simpa only [he] using Owner000PureRead000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow006 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow006,j];omega)
    simpa only [he] using Owner000PureRead006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow012 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow012,j];omega)
    simpa only [he] using Owner000PureRead012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow018 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow018,j];omega)
    simpa only [he] using Owner000PureRead018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:R5ActualR192Owner000PureChunkRow024 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow024,j];omega)
    simpa only [he] using Owner000PureRead024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:R5ActualR192Owner000PureChunkRow030 j=i:=Fin.ext (by dsimp [R5ActualR192Owner000PureChunkRow030,j];omega)
  simpa only [he] using Owner000PureRead030 j
#print axioms Owner000PureRead
end FACombo.R5.R5ActualR1922039

