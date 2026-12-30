import R5ActualR207Owner000PureData2039
namespace FACombo.R5.R5ActualR2072039
def ownerRow24 (i:Fin 6):Fin 32:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem ownerWidth24 : ∀i:Fin 6,Owner000LeftPack[(ownerRow24 i).val]!<1000003^132 := by decide +kernel
theorem ownerRead24 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner000Nat (ownerRow24 i))=Owner000LeftPack[(ownerRow24 i).val]! := by decide +kernel
#print axioms ownerWidth24
#print axioms ownerRead24
end FACombo.R5.R5ActualR2072039

