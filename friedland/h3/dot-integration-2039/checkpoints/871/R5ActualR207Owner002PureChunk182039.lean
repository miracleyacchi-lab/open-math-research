import R5ActualR207Owner002PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner002Row18 (i:Fin 6):Fin 32:=⟨18+i.val,by have h:=i.isLt;omega⟩
theorem owner002Width18 : ∀i:Fin 6,Owner002LeftPack[(owner002Row18 i).val]!<1000003^132 := by decide +kernel
theorem owner002Read18 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner002Nat (owner002Row18 i))=Owner002LeftPack[(owner002Row18 i).val]! := by decide +kernel
#print axioms owner002Width18
#print axioms owner002Read18
end FACombo.R5.R5ActualR2072039

