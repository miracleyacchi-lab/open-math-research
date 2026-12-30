import R5ActualR192Owner000PureData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192Owner000PureChunkRow030 (i:Fin 2) : Fin 32:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem Owner000PureWidth030 : ∀i:Fin 2, Owner000LeftPack[(R5ActualR192Owner000PureChunkRow030 i).val]!<1009^162 := by decide +kernel
#print axioms Owner000PureWidth030
theorem Owner000PureRead030 : ∀i:Fin 2, pureEncode192 1009 162 (Owner000Nat (R5ActualR192Owner000PureChunkRow030 i))=Owner000LeftPack[(R5ActualR192Owner000PureChunkRow030 i).val]! := by decide +kernel
#print axioms Owner000PureRead030
end FACombo.R5.R5ActualR1922039

