import R5ActualR207Owner002PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner002Row00 (i:Fin 6):Fin 32:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem owner002Width00 : ∀i:Fin 6,Owner002LeftPack[(owner002Row00 i).val]!<1000003^132 := by decide +kernel
theorem owner002Read00 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner002Nat (owner002Row00 i))=Owner002LeftPack[(owner002Row00 i).val]! := by decide +kernel
#print axioms owner002Width00
#print axioms owner002Read00
end FACombo.R5.R5ActualR2072039

