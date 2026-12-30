import R5ActualR207Owner000PureData2039
namespace FACombo.R5.R5ActualR2072039
def ownerRow18 (i:Fin 6):Fin 32:=⟨18+i.val,by have h:=i.isLt;omega⟩
theorem ownerWidth18 : ∀i:Fin 6,Owner000LeftPack[(ownerRow18 i).val]!<1000003^132 := by decide +kernel
theorem ownerRead18 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner000Nat (ownerRow18 i))=Owner000LeftPack[(ownerRow18 i).val]! := by decide +kernel
#print axioms ownerWidth18
#print axioms ownerRead18
end FACombo.R5.R5ActualR2072039

