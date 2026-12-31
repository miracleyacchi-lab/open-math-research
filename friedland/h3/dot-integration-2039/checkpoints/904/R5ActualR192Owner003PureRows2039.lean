import R5ActualR192Owner003PureData2039
namespace FACombo.R5.R5ActualR1922039
def Owner003Row000 (i:Fin 6) : Fin 32 := ⟨0+i.val,by have h:=i.isLt;omega⟩
theorem Owner003PureWidth000 : ∀i:Fin 6,Owner003LeftPack[(Owner003Row000 i).val]!<1009^162 := by decide +kernel
theorem Owner003PureRead000 : ∀i:Fin 6,pureEncode192 1009 162 (Owner003Nat (Owner003Row000 i))=Owner003LeftPack[(Owner003Row000 i).val]! := by decide +kernel
#print axioms Owner003PureWidth000
#print axioms Owner003PureRead000
def Owner003Row006 (i:Fin 6) : Fin 32 := ⟨6+i.val,by have h:=i.isLt;omega⟩
theorem Owner003PureWidth006 : ∀i:Fin 6,Owner003LeftPack[(Owner003Row006 i).val]!<1009^162 := by decide +kernel
theorem Owner003PureRead006 : ∀i:Fin 6,pureEncode192 1009 162 (Owner003Nat (Owner003Row006 i))=Owner003LeftPack[(Owner003Row006 i).val]! := by decide +kernel
#print axioms Owner003PureWidth006
#print axioms Owner003PureRead006
def Owner003Row012 (i:Fin 6) : Fin 32 := ⟨12+i.val,by have h:=i.isLt;omega⟩
theorem Owner003PureWidth012 : ∀i:Fin 6,Owner003LeftPack[(Owner003Row012 i).val]!<1009^162 := by decide +kernel
theorem Owner003PureRead012 : ∀i:Fin 6,pureEncode192 1009 162 (Owner003Nat (Owner003Row012 i))=Owner003LeftPack[(Owner003Row012 i).val]! := by decide +kernel
#print axioms Owner003PureWidth012
#print axioms Owner003PureRead012
def Owner003Row018 (i:Fin 6) : Fin 32 := ⟨18+i.val,by have h:=i.isLt;omega⟩
theorem Owner003PureWidth018 : ∀i:Fin 6,Owner003LeftPack[(Owner003Row018 i).val]!<1009^162 := by decide +kernel
theorem Owner003PureRead018 : ∀i:Fin 6,pureEncode192 1009 162 (Owner003Nat (Owner003Row018 i))=Owner003LeftPack[(Owner003Row018 i).val]! := by decide +kernel
#print axioms Owner003PureWidth018
#print axioms Owner003PureRead018
def Owner003Row024 (i:Fin 6) : Fin 32 := ⟨24+i.val,by have h:=i.isLt;omega⟩
theorem Owner003PureWidth024 : ∀i:Fin 6,Owner003LeftPack[(Owner003Row024 i).val]!<1009^162 := by decide +kernel
theorem Owner003PureRead024 : ∀i:Fin 6,pureEncode192 1009 162 (Owner003Nat (Owner003Row024 i))=Owner003LeftPack[(Owner003Row024 i).val]! := by decide +kernel
#print axioms Owner003PureWidth024
#print axioms Owner003PureRead024
def Owner003Row030 (i:Fin 2) : Fin 32 := ⟨30+i.val,by have h:=i.isLt;omega⟩
theorem Owner003PureWidth030 : ∀i:Fin 2,Owner003LeftPack[(Owner003Row030 i).val]!<1009^162 := by decide +kernel
theorem Owner003PureRead030 : ∀i:Fin 2,pureEncode192 1009 162 (Owner003Nat (Owner003Row030 i))=Owner003LeftPack[(Owner003Row030 i).val]! := by decide +kernel
#print axioms Owner003PureWidth030
#print axioms Owner003PureRead030
theorem Owner003PureWidth : ∀i:Fin 32, Owner003LeftPack[i.val]!<1009^162 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:Owner003Row000 j=i:=Fin.ext (by dsimp [Owner003Row000,j];omega)
    simpa only [he] using Owner003PureWidth000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:Owner003Row006 j=i:=Fin.ext (by dsimp [Owner003Row006,j];omega)
    simpa only [he] using Owner003PureWidth006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:Owner003Row012 j=i:=Fin.ext (by dsimp [Owner003Row012,j];omega)
    simpa only [he] using Owner003PureWidth012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:Owner003Row018 j=i:=Fin.ext (by dsimp [Owner003Row018,j];omega)
    simpa only [he] using Owner003PureWidth018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:Owner003Row024 j=i:=Fin.ext (by dsimp [Owner003Row024,j];omega)
    simpa only [he] using Owner003PureWidth024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:Owner003Row030 j=i:=Fin.ext (by dsimp [Owner003Row030,j];omega)
  simpa only [he] using Owner003PureWidth030 j
#print axioms Owner003PureWidth
theorem Owner003PureRead : ∀i:Fin 32, pureEncode192 1009 162 (Owner003Nat i)=Owner003LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:Owner003Row000 j=i:=Fin.ext (by dsimp [Owner003Row000,j];omega)
    simpa only [he] using Owner003PureRead000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:Owner003Row006 j=i:=Fin.ext (by dsimp [Owner003Row006,j];omega)
    simpa only [he] using Owner003PureRead006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:Owner003Row012 j=i:=Fin.ext (by dsimp [Owner003Row012,j];omega)
    simpa only [he] using Owner003PureRead012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:Owner003Row018 j=i:=Fin.ext (by dsimp [Owner003Row018,j];omega)
    simpa only [he] using Owner003PureRead018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:Owner003Row024 j=i:=Fin.ext (by dsimp [Owner003Row024,j];omega)
    simpa only [he] using Owner003PureRead024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:Owner003Row030 j=i:=Fin.ext (by dsimp [Owner003Row030,j];omega)
  simpa only [he] using Owner003PureRead030 j
#print axioms Owner003PureRead
end FACombo.R5.R5ActualR1922039

