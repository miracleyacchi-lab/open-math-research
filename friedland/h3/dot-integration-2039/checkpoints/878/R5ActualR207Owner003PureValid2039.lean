import R5ActualR207Owner003PureChunk002039
import R5ActualR207Owner003PureChunk062039
import R5ActualR207Owner003PureChunk122039
import R5ActualR207Owner003PureChunk182039
import R5ActualR207Owner003PureChunk242039
import R5ActualR207Owner003PureChunk302039
namespace FACombo.R5.R5ActualR2072039
theorem Owner003PureWidth : ∀i:Fin 32,Owner003LeftPack[i.val]!<1000003^132 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:owner003Row00 j=i:=Fin.ext (by dsimp [owner003Row00,j];omega)
    simpa only [he] using owner003Width00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:owner003Row06 j=i:=Fin.ext (by dsimp [owner003Row06,j];omega)
    simpa only [he] using owner003Width06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:owner003Row12 j=i:=Fin.ext (by dsimp [owner003Row12,j];omega)
    simpa only [he] using owner003Width12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:owner003Row18 j=i:=Fin.ext (by dsimp [owner003Row18,j];omega)
    simpa only [he] using owner003Width18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:owner003Row24 j=i:=Fin.ext (by dsimp [owner003Row24,j];omega)
    simpa only [he] using owner003Width24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:owner003Row30 j=i:=Fin.ext (by dsimp [owner003Row30,j];omega)
  simpa only [he] using owner003Width30 j
#print axioms Owner003PureWidth
theorem Owner003PureRead : ∀i:Fin 32,pureEncode207 1000003 132 (Owner003Nat i)=Owner003LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:owner003Row00 j=i:=Fin.ext (by dsimp [owner003Row00,j];omega)
    simpa only [he] using owner003Read00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:owner003Row06 j=i:=Fin.ext (by dsimp [owner003Row06,j];omega)
    simpa only [he] using owner003Read06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:owner003Row12 j=i:=Fin.ext (by dsimp [owner003Row12,j];omega)
    simpa only [he] using owner003Read12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:owner003Row18 j=i:=Fin.ext (by dsimp [owner003Row18,j];omega)
    simpa only [he] using owner003Read18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:owner003Row24 j=i:=Fin.ext (by dsimp [owner003Row24,j];omega)
    simpa only [he] using owner003Read24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:owner003Row30 j=i:=Fin.ext (by dsimp [owner003Row30,j];omega)
  simpa only [he] using owner003Read30 j
#print axioms Owner003PureRead
end FACombo.R5.R5ActualR2072039

