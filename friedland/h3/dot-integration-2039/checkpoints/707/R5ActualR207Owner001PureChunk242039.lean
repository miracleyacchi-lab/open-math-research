import R5ActualR207Owner001PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner001Row24 (i:Fin 6):Fin 32:=⟨24+i.val,by have h:=i.isLt;omega⟩
theorem owner001Width24 : ∀i:Fin 6,Owner001LeftPack[(owner001Row24 i).val]!<1000003^132 := by decide +kernel
theorem owner001Read24 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner001Nat (owner001Row24 i))=Owner001LeftPack[(owner001Row24 i).val]! := by decide +kernel
#print axioms owner001Width24
#print axioms owner001Read24
end FACombo.R5.R5ActualR2072039

