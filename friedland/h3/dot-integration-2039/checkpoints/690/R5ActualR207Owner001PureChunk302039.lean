import R5ActualR207Owner001PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner001Row30 (i:Fin 2):Fin 32:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem owner001Width30 : ∀i:Fin 2,Owner001LeftPack[(owner001Row30 i).val]!<1000003^132 := by decide +kernel
theorem owner001Read30 : ∀i:Fin 2,pureEncode207 1000003 132 (Owner001Nat (owner001Row30 i))=Owner001LeftPack[(owner001Row30 i).val]! := by decide +kernel
#print axioms owner001Width30
#print axioms owner001Read30
end FACombo.R5.R5ActualR2072039

