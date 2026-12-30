import R5ActualR207Owner002PureChunk002039
import R5ActualR207Owner002PureChunk062039
import R5ActualR207Owner002PureChunk122039
import R5ActualR207Owner002PureChunk182039
import R5ActualR207Owner002PureChunk242039
import R5ActualR207Owner002PureChunk302039
namespace FACombo.R5.R5ActualR2072039
theorem Owner002PureWidth : ∀i:Fin 32,Owner002LeftPack[i.val]!<1000003^132 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:owner002Row00 j=i:=Fin.ext (by dsimp [owner002Row00,j];omega)
    simpa only [he] using owner002Width00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:owner002Row06 j=i:=Fin.ext (by dsimp [owner002Row06,j];omega)
    simpa only [he] using owner002Width06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:owner002Row12 j=i:=Fin.ext (by dsimp [owner002Row12,j];omega)
    simpa only [he] using owner002Width12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:owner002Row18 j=i:=Fin.ext (by dsimp [owner002Row18,j];omega)
    simpa only [he] using owner002Width18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:owner002Row24 j=i:=Fin.ext (by dsimp [owner002Row24,j];omega)
    simpa only [he] using owner002Width24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:owner002Row30 j=i:=Fin.ext (by dsimp [owner002Row30,j];omega)
  simpa only [he] using owner002Width30 j
#print axioms Owner002PureWidth
theorem Owner002PureRead : ∀i:Fin 32,pureEncode207 1000003 132 (Owner002Nat i)=Owner002LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:owner002Row00 j=i:=Fin.ext (by dsimp [owner002Row00,j];omega)
    simpa only [he] using owner002Read00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:owner002Row06 j=i:=Fin.ext (by dsimp [owner002Row06,j];omega)
    simpa only [he] using owner002Read06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:owner002Row12 j=i:=Fin.ext (by dsimp [owner002Row12,j];omega)
    simpa only [he] using owner002Read12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:owner002Row18 j=i:=Fin.ext (by dsimp [owner002Row18,j];omega)
    simpa only [he] using owner002Read18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:owner002Row24 j=i:=Fin.ext (by dsimp [owner002Row24,j];omega)
    simpa only [he] using owner002Read24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:owner002Row30 j=i:=Fin.ext (by dsimp [owner002Row30,j];omega)
  simpa only [he] using owner002Read30 j
#print axioms Owner002PureRead
end FACombo.R5.R5ActualR2072039

