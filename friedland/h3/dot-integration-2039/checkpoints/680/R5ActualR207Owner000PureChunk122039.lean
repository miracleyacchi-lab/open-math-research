import R5ActualR207Owner000PureData2039
namespace FACombo.R5.R5ActualR2072039
def ownerRow12 (i:Fin 6):Fin 32:=⟨12+i.val,by have h:=i.isLt;omega⟩
theorem ownerWidth12 : ∀i:Fin 6,Owner000LeftPack[(ownerRow12 i).val]!<1000003^132 := by decide +kernel
theorem ownerRead12 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner000Nat (ownerRow12 i))=Owner000LeftPack[(ownerRow12 i).val]! := by decide +kernel
#print axioms ownerWidth12
#print axioms ownerRead12
end FACombo.R5.R5ActualR2072039

