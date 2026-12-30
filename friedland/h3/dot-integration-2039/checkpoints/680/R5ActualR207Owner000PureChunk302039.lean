import R5ActualR207Owner000PureData2039
namespace FACombo.R5.R5ActualR2072039
def ownerRow30 (i:Fin 2):Fin 32:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem ownerWidth30 : ∀i:Fin 2,Owner000LeftPack[(ownerRow30 i).val]!<1000003^132 := by decide +kernel
theorem ownerRead30 : ∀i:Fin 2,pureEncode207 1000003 132 (Owner000Nat (ownerRow30 i))=Owner000LeftPack[(ownerRow30 i).val]! := by decide +kernel
#print axioms ownerWidth30
#print axioms ownerRead30
end FACombo.R5.R5ActualR2072039

