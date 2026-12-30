import R5ActualR207Owner000PureData2039
namespace FACombo.R5.R5ActualR2072039
def ownerRow00 (i:Fin 6):Fin 32:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem ownerWidth00 : ∀i:Fin 6,Owner000LeftPack[(ownerRow00 i).val]!<1000003^132 := by decide +kernel
theorem ownerRead00 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner000Nat (ownerRow00 i))=Owner000LeftPack[(ownerRow00 i).val]! := by decide +kernel
#print axioms ownerWidth00
#print axioms ownerRead00
end FACombo.R5.R5ActualR2072039

