import R5ActualR207Owner000PureData2039
namespace FACombo.R5.R5ActualR2072039
def ownerRow06 (i:Fin 6):Fin 32:=⟨6+i.val,by have h:=i.isLt;omega⟩
theorem ownerWidth06 : ∀i:Fin 6,Owner000LeftPack[(ownerRow06 i).val]!<1000003^132 := by decide +kernel
theorem ownerRead06 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner000Nat (ownerRow06 i))=Owner000LeftPack[(ownerRow06 i).val]! := by decide +kernel
#print axioms ownerWidth06
#print axioms ownerRead06
end FACombo.R5.R5ActualR2072039

