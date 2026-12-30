import R5ActualR207Owner001PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner001Row06 (i:Fin 6):Fin 32:=⟨6+i.val,by have h:=i.isLt;omega⟩
theorem owner001Width06 : ∀i:Fin 6,Owner001LeftPack[(owner001Row06 i).val]!<1000003^132 := by decide +kernel
theorem owner001Read06 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner001Nat (owner001Row06 i))=Owner001LeftPack[(owner001Row06 i).val]! := by decide +kernel
#print axioms owner001Width06
#print axioms owner001Read06
end FACombo.R5.R5ActualR2072039

