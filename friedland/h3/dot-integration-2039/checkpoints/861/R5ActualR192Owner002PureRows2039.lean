import R5ActualR192Owner002PureData2039
namespace FACombo.R5.R5ActualR1922039
def Owner002Row000 (i:Fin 6) : Fin 32 := ⟨0+i.val,by have h:=i.isLt;omega⟩
theorem Owner002PureWidth000 : ∀i:Fin 6,Owner002LeftPack[(Owner002Row000 i).val]!<1009^162 := by decide +kernel
theorem Owner002PureRead000 : ∀i:Fin 6,pureEncode192 1009 162 (Owner002Nat (Owner002Row000 i))=Owner002LeftPack[(Owner002Row000 i).val]! := by decide +kernel
#print axioms Owner002PureWidth000
#print axioms Owner002PureRead000
def Owner002Row006 (i:Fin 6) : Fin 32 := ⟨6+i.val,by have h:=i.isLt;omega⟩
theorem Owner002PureWidth006 : ∀i:Fin 6,Owner002LeftPack[(Owner002Row006 i).val]!<1009^162 := by decide +kernel
theorem Owner002PureRead006 : ∀i:Fin 6,pureEncode192 1009 162 (Owner002Nat (Owner002Row006 i))=Owner002LeftPack[(Owner002Row006 i).val]! := by decide +kernel
#print axioms Owner002PureWidth006
#print axioms Owner002PureRead006
def Owner002Row012 (i:Fin 6) : Fin 32 := ⟨12+i.val,by have h:=i.isLt;omega⟩
theorem Owner002PureWidth012 : ∀i:Fin 6,Owner002LeftPack[(Owner002Row012 i).val]!<1009^162 := by decide +kernel
theorem Owner002PureRead012 : ∀i:Fin 6,pureEncode192 1009 162 (Owner002Nat (Owner002Row012 i))=Owner002LeftPack[(Owner002Row012 i).val]! := by decide +kernel
#print axioms Owner002PureWidth012
#print axioms Owner002PureRead012
def Owner002Row018 (i:Fin 6) : Fin 32 := ⟨18+i.val,by have h:=i.isLt;omega⟩
theorem Owner002PureWidth018 : ∀i:Fin 6,Owner002LeftPack[(Owner002Row018 i).val]!<1009^162 := by decide +kernel
theorem Owner002PureRead018 : ∀i:Fin 6,pureEncode192 1009 162 (Owner002Nat (Owner002Row018 i))=Owner002LeftPack[(Owner002Row018 i).val]! := by decide +kernel
#print axioms Owner002PureWidth018
#print axioms Owner002PureRead018
def Owner002Row024 (i:Fin 6) : Fin 32 := ⟨24+i.val,by have h:=i.isLt;omega⟩
theorem Owner002PureWidth024 : ∀i:Fin 6,Owner002LeftPack[(Owner002Row024 i).val]!<1009^162 := by decide +kernel
theorem Owner002PureRead024 : ∀i:Fin 6,pureEncode192 1009 162 (Owner002Nat (Owner002Row024 i))=Owner002LeftPack[(Owner002Row024 i).val]! := by decide +kernel
#print axioms Owner002PureWidth024
#print axioms Owner002PureRead024
def Owner002Row030 (i:Fin 2) : Fin 32 := ⟨30+i.val,by have h:=i.isLt;omega⟩
theorem Owner002PureWidth030 : ∀i:Fin 2,Owner002LeftPack[(Owner002Row030 i).val]!<1009^162 := by decide +kernel
theorem Owner002PureRead030 : ∀i:Fin 2,pureEncode192 1009 162 (Owner002Nat (Owner002Row030 i))=Owner002LeftPack[(Owner002Row030 i).val]! := by decide +kernel
#print axioms Owner002PureWidth030
#print axioms Owner002PureRead030
theorem Owner002PureWidth : ∀i:Fin 32, Owner002LeftPack[i.val]!<1009^162 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:Owner002Row000 j=i:=Fin.ext (by dsimp [Owner002Row000,j];omega)
    simpa only [he] using Owner002PureWidth000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:Owner002Row006 j=i:=Fin.ext (by dsimp [Owner002Row006,j];omega)
    simpa only [he] using Owner002PureWidth006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:Owner002Row012 j=i:=Fin.ext (by dsimp [Owner002Row012,j];omega)
    simpa only [he] using Owner002PureWidth012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:Owner002Row018 j=i:=Fin.ext (by dsimp [Owner002Row018,j];omega)
    simpa only [he] using Owner002PureWidth018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:Owner002Row024 j=i:=Fin.ext (by dsimp [Owner002Row024,j];omega)
    simpa only [he] using Owner002PureWidth024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:Owner002Row030 j=i:=Fin.ext (by dsimp [Owner002Row030,j];omega)
  simpa only [he] using Owner002PureWidth030 j
#print axioms Owner002PureWidth
theorem Owner002PureRead : ∀i:Fin 32, pureEncode192 1009 162 (Owner002Nat i)=Owner002LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:Owner002Row000 j=i:=Fin.ext (by dsimp [Owner002Row000,j];omega)
    simpa only [he] using Owner002PureRead000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:Owner002Row006 j=i:=Fin.ext (by dsimp [Owner002Row006,j];omega)
    simpa only [he] using Owner002PureRead006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:Owner002Row012 j=i:=Fin.ext (by dsimp [Owner002Row012,j];omega)
    simpa only [he] using Owner002PureRead012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:Owner002Row018 j=i:=Fin.ext (by dsimp [Owner002Row018,j];omega)
    simpa only [he] using Owner002PureRead018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:Owner002Row024 j=i:=Fin.ext (by dsimp [Owner002Row024,j];omega)
    simpa only [he] using Owner002PureRead024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:Owner002Row030 j=i:=Fin.ext (by dsimp [Owner002Row030,j];omega)
  simpa only [he] using Owner002PureRead030 j
#print axioms Owner002PureRead
end FACombo.R5.R5ActualR1922039

