import R5ActualR192Owner000PureData2039
namespace FACombo.R5.R5ActualR1922039
def R5ActualR192Owner000PureChunkRow012 (i:Fin 6) : Fin 32:=⟨12+i.val,by have h:=i.isLt;omega⟩
theorem Owner000PureWidth012 : ∀i:Fin 6, Owner000LeftPack[(R5ActualR192Owner000PureChunkRow012 i).val]!<1009^162 := by decide +kernel
#print axioms Owner000PureWidth012
theorem Owner000PureRead012 : ∀i:Fin 6, pureEncode192 1009 162 (Owner000Nat (R5ActualR192Owner000PureChunkRow012 i))=Owner000LeftPack[(R5ActualR192Owner000PureChunkRow012 i).val]! := by decide +kernel
#print axioms Owner000PureRead012
end FACombo.R5.R5ActualR1922039

