import R5ActualR192Owner000PureData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192Owner000PureChunkRow024 (i:Fin 6) : Fin 32:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem Owner000PureWidth024 : ∀i:Fin 6, Owner000LeftPack[(R5ActualR192Owner000PureChunkRow024 i).val]!<1009^162 := by decide +kernel
#print axioms Owner000PureWidth024
theorem Owner000PureRead024 : ∀i:Fin 6, pureEncode192 1009 162 (Owner000Nat (R5ActualR192Owner000PureChunkRow024 i))=Owner000LeftPack[(R5ActualR192Owner000PureChunkRow024 i).val]! := by decide +kernel
#print axioms Owner000PureRead024
end FACombo.R5.R5ActualR1922039

