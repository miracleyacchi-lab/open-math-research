import R5ActualR207Owner001PureChunk002039
import R5ActualR207Owner001PureChunk062039
import R5ActualR207Owner001PureChunk122039
import R5ActualR207Owner001PureChunk182039
import R5ActualR207Owner001PureChunk242039
import R5ActualR207Owner001PureChunk302039
namespace FACombo.R5.R5ActualR2072039
theorem Owner001PureWidth : ∀i:Fin 32,Owner001LeftPack[i.val]!<1000003^132 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:owner001Row00 j=i:=Fin.ext (by dsimp [owner001Row00,j];omega)
    simpa only [he] using owner001Width00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:owner001Row06 j=i:=Fin.ext (by dsimp [owner001Row06,j];omega)
    simpa only [he] using owner001Width06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:owner001Row12 j=i:=Fin.ext (by dsimp [owner001Row12,j];omega)
    simpa only [he] using owner001Width12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:owner001Row18 j=i:=Fin.ext (by dsimp [owner001Row18,j];omega)
    simpa only [he] using owner001Width18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:owner001Row24 j=i:=Fin.ext (by dsimp [owner001Row24,j];omega)
    simpa only [he] using owner001Width24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:owner001Row30 j=i:=Fin.ext (by dsimp [owner001Row30,j];omega)
  simpa only [he] using owner001Width30 j
#print axioms Owner001PureWidth
theorem Owner001PureRead : ∀i:Fin 32,pureEncode207 1000003 132 (Owner001Nat i)=Owner001LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:owner001Row00 j=i:=Fin.ext (by dsimp [owner001Row00,j];omega)
    simpa only [he] using owner001Read00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:owner001Row06 j=i:=Fin.ext (by dsimp [owner001Row06,j];omega)
    simpa only [he] using owner001Read06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:owner001Row12 j=i:=Fin.ext (by dsimp [owner001Row12,j];omega)
    simpa only [he] using owner001Read12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:owner001Row18 j=i:=Fin.ext (by dsimp [owner001Row18,j];omega)
    simpa only [he] using owner001Read18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:owner001Row24 j=i:=Fin.ext (by dsimp [owner001Row24,j];omega)
    simpa only [he] using owner001Read24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:owner001Row30 j=i:=Fin.ext (by dsimp [owner001Row30,j];omega)
  simpa only [he] using owner001Read30 j
#print axioms Owner001PureRead
end FACombo.R5.R5ActualR2072039

