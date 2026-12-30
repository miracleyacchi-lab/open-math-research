import R5ActualR207Owner001PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner001Row00 (i:Fin 6):Fin 32:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem owner001Width00 : ∀i:Fin 6,Owner001LeftPack[(owner001Row00 i).val]!<1000003^132 := by decide +kernel
theorem owner001Read00 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner001Nat (owner001Row00 i))=Owner001LeftPack[(owner001Row00 i).val]! := by decide +kernel
#print axioms owner001Width00
#print axioms owner001Read00
end FACombo.R5.R5ActualR2072039

