import R5ActualR192Owner001PureData2039
namespace FACombo.R5.R5ActualR1922039
def Owner001Row000 (i:Fin 6) : Fin 32 := ⟨0+i.val,by have h:=i.isLt;omega⟩
theorem Owner001PureWidth000 : ∀i:Fin 6,Owner001LeftPack[(Owner001Row000 i).val]!<1009^162 := by decide +kernel
theorem Owner001PureRead000 : ∀i:Fin 6,pureEncode192 1009 162 (Owner001Nat (Owner001Row000 i))=Owner001LeftPack[(Owner001Row000 i).val]! := by decide +kernel
#print axioms Owner001PureWidth000
#print axioms Owner001PureRead000
def Owner001Row006 (i:Fin 6) : Fin 32 := ⟨6+i.val,by have h:=i.isLt;omega⟩
theorem Owner001PureWidth006 : ∀i:Fin 6,Owner001LeftPack[(Owner001Row006 i).val]!<1009^162 := by decide +kernel
theorem Owner001PureRead006 : ∀i:Fin 6,pureEncode192 1009 162 (Owner001Nat (Owner001Row006 i))=Owner001LeftPack[(Owner001Row006 i).val]! := by decide +kernel
#print axioms Owner001PureWidth006
#print axioms Owner001PureRead006
def Owner001Row012 (i:Fin 6) : Fin 32 := ⟨12+i.val,by have h:=i.isLt;omega⟩
theorem Owner001PureWidth012 : ∀i:Fin 6,Owner001LeftPack[(Owner001Row012 i).val]!<1009^162 := by decide +kernel
theorem Owner001PureRead012 : ∀i:Fin 6,pureEncode192 1009 162 (Owner001Nat (Owner001Row012 i))=Owner001LeftPack[(Owner001Row012 i).val]! := by decide +kernel
#print axioms Owner001PureWidth012
#print axioms Owner001PureRead012
def Owner001Row018 (i:Fin 6) : Fin 32 := ⟨18+i.val,by have h:=i.isLt;omega⟩
theorem Owner001PureWidth018 : ∀i:Fin 6,Owner001LeftPack[(Owner001Row018 i).val]!<1009^162 := by decide +kernel
theorem Owner001PureRead018 : ∀i:Fin 6,pureEncode192 1009 162 (Owner001Nat (Owner001Row018 i))=Owner001LeftPack[(Owner001Row018 i).val]! := by decide +kernel
#print axioms Owner001PureWidth018
#print axioms Owner001PureRead018
def Owner001Row024 (i:Fin 6) : Fin 32 := ⟨24+i.val,by have h:=i.isLt;omega⟩
theorem Owner001PureWidth024 : ∀i:Fin 6,Owner001LeftPack[(Owner001Row024 i).val]!<1009^162 := by decide +kernel
theorem Owner001PureRead024 : ∀i:Fin 6,pureEncode192 1009 162 (Owner001Nat (Owner001Row024 i))=Owner001LeftPack[(Owner001Row024 i).val]! := by decide +kernel
#print axioms Owner001PureWidth024
#print axioms Owner001PureRead024
def Owner001Row030 (i:Fin 2) : Fin 32 := ⟨30+i.val,by have h:=i.isLt;omega⟩
theorem Owner001PureWidth030 : ∀i:Fin 2,Owner001LeftPack[(Owner001Row030 i).val]!<1009^162 := by decide +kernel
theorem Owner001PureRead030 : ∀i:Fin 2,pureEncode192 1009 162 (Owner001Nat (Owner001Row030 i))=Owner001LeftPack[(Owner001Row030 i).val]! := by decide +kernel
#print axioms Owner001PureWidth030
#print axioms Owner001PureRead030
theorem Owner001PureWidth : ∀i:Fin 32, Owner001LeftPack[i.val]!<1009^162 := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:Owner001Row000 j=i:=Fin.ext (by dsimp [Owner001Row000,j];omega)
    simpa only [he] using Owner001PureWidth000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:Owner001Row006 j=i:=Fin.ext (by dsimp [Owner001Row006,j];omega)
    simpa only [he] using Owner001PureWidth006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:Owner001Row012 j=i:=Fin.ext (by dsimp [Owner001Row012,j];omega)
    simpa only [he] using Owner001PureWidth012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:Owner001Row018 j=i:=Fin.ext (by dsimp [Owner001Row018,j];omega)
    simpa only [he] using Owner001PureWidth018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:Owner001Row024 j=i:=Fin.ext (by dsimp [Owner001Row024,j];omega)
    simpa only [he] using Owner001PureWidth024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:Owner001Row030 j=i:=Fin.ext (by dsimp [Owner001Row030,j];omega)
  simpa only [he] using Owner001PureWidth030 j
#print axioms Owner001PureWidth
theorem Owner001PureRead : ∀i:Fin 32, pureEncode192 1009 162 (Owner001Nat i)=Owner001LeftPack[i.val]! := by
  intro i
  by_cases hr:i.val<6
  · let j:Fin 6:=⟨i.val-0,by omega⟩
    have he:Owner001Row000 j=i:=Fin.ext (by dsimp [Owner001Row000,j];omega)
    simpa only [he] using Owner001PureRead000 j
  by_cases hr:i.val<12
  · let j:Fin 6:=⟨i.val-6,by omega⟩
    have he:Owner001Row006 j=i:=Fin.ext (by dsimp [Owner001Row006,j];omega)
    simpa only [he] using Owner001PureRead006 j
  by_cases hr:i.val<18
  · let j:Fin 6:=⟨i.val-12,by omega⟩
    have he:Owner001Row012 j=i:=Fin.ext (by dsimp [Owner001Row012,j];omega)
    simpa only [he] using Owner001PureRead012 j
  by_cases hr:i.val<24
  · let j:Fin 6:=⟨i.val-18,by omega⟩
    have he:Owner001Row018 j=i:=Fin.ext (by dsimp [Owner001Row018,j];omega)
    simpa only [he] using Owner001PureRead018 j
  by_cases hr:i.val<30
  · let j:Fin 6:=⟨i.val-24,by omega⟩
    have he:Owner001Row024 j=i:=Fin.ext (by dsimp [Owner001Row024,j];omega)
    simpa only [he] using Owner001PureRead024 j
  let j:Fin 2:=⟨i.val-30,by have h:=i.isLt;omega⟩
  have he:Owner001Row030 j=i:=Fin.ext (by dsimp [Owner001Row030,j];omega)
  simpa only [he] using Owner001PureRead030 j
#print axioms Owner001PureRead
end FACombo.R5.R5ActualR1922039

