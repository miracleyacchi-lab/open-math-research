import R5ActualR207Owner003PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner003Row00 (i:Fin 6):Fin 32:=⟨0+i.val,by have h:=i.isLt;omega⟩
theorem owner003Width00 : ∀i:Fin 6,Owner003LeftPack[(owner003Row00 i).val]!<1000003^132 := by decide +kernel
theorem owner003Read00 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner003Nat (owner003Row00 i))=Owner003LeftPack[(owner003Row00 i).val]! := by decide +kernel
#print axioms owner003Width00
#print axioms owner003Read00
end FACombo.R5.R5ActualR2072039

