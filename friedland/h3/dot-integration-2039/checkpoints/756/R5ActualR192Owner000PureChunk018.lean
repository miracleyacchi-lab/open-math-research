import R5ActualR192Owner000PureData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192Owner000PureChunkRow018 (i:Fin 6) : Fin 32:=⟨18+i.val,by have h:=i.isLt;omega⟩
theorem Owner000PureWidth018 : ∀i:Fin 6, Owner000LeftPack[(R5ActualR192Owner000PureChunkRow018 i).val]!<1009^162 := by decide +kernel
#print axioms Owner000PureWidth018
theorem Owner000PureRead018 : ∀i:Fin 6, pureEncode192 1009 162 (Owner000Nat (R5ActualR192Owner000PureChunkRow018 i))=Owner000LeftPack[(R5ActualR192Owner000PureChunkRow018 i).val]! := by decide +kernel
#print axioms Owner000PureRead018
end FACombo.R5.R5ActualR1922039

