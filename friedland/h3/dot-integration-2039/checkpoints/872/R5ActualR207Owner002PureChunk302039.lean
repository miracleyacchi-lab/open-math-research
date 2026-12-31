import R5ActualR207Owner002PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner002Row30 (i:Fin 2):Fin 32:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem owner002Width30 : ∀i:Fin 2,Owner002LeftPack[(owner002Row30 i).val]!<1000003^132 := by decide +kernel
theorem owner002Read30 : ∀i:Fin 2,pureEncode207 1000003 132 (Owner002Nat (owner002Row30 i))=Owner002LeftPack[(owner002Row30 i).val]! := by decide +kernel
#print axioms owner002Width30
#print axioms owner002Read30
end FACombo.R5.R5ActualR2072039

