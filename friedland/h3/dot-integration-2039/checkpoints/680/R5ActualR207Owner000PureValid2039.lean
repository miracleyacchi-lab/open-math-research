import R5ActualR207Owner000PureChunk002039
import R5ActualR207Owner000PureChunk062039
import R5ActualR207Owner000PureChunk122039
import R5ActualR207Owner000PureChunk182039
import R5ActualR207Owner000PureChunk242039
import R5ActualR207Owner000PureChunk302039
namespace FACombo.R5.R5ActualR2072039
theorem Owner000PureWidth : ∀i:Fin 32,Owner000LeftPack[i.val]!<1000003^132 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:ownerRow00 j=i:=Fin.ext (by dsimp [ownerRow00,j];omega)
    simpa only [he] using ownerWidth00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:ownerRow06 j=i:=Fin.ext (by dsimp [ownerRow06,j];omega)
    simpa only [he] using ownerWidth06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:ownerRow12 j=i:=Fin.ext (by dsimp [ownerRow12,j];omega)
    simpa only [he] using ownerWidth12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:ownerRow18 j=i:=Fin.ext (by dsimp [ownerRow18,j];omega)
    simpa only [he] using ownerWidth18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:ownerRow24 j=i:=Fin.ext (by dsimp [ownerRow24,j];omega)
    simpa only [he] using ownerWidth24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:ownerRow30 j=i:=Fin.ext (by dsimp [ownerRow30,j];omega)
  simpa only [he] using ownerWidth30 j
#print axioms Owner000PureWidth
theorem Owner000PureRead : ∀i:Fin 32,pureEncode207 1000003 132 (Owner000Nat i)=Owner000LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:ownerRow00 j=i:=Fin.ext (by dsimp [ownerRow00,j];omega)
    simpa only [he] using ownerRead00 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:ownerRow06 j=i:=Fin.ext (by dsimp [ownerRow06,j];omega)
    simpa only [he] using ownerRead06 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:ownerRow12 j=i:=Fin.ext (by dsimp [ownerRow12,j];omega)
    simpa only [he] using ownerRead12 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:ownerRow18 j=i:=Fin.ext (by dsimp [ownerRow18,j];omega)
    simpa only [he] using ownerRead18 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:ownerRow24 j=i:=Fin.ext (by dsimp [ownerRow24,j];omega)
    simpa only [he] using ownerRead24 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:ownerRow30 j=i:=Fin.ext (by dsimp [ownerRow30,j];omega)
  simpa only [he] using ownerRead30 j
#print axioms Owner000PureRead
end FACombo.R5.R5ActualR2072039

