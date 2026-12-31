import R5ActualR207Owner003PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner003Row12 (i:Fin 6):Fin 32:=⟨12+i.val,by have h:=i.isLt;omega⟩
theorem owner003Width12 : ∀i:Fin 6,Owner003LeftPack[(owner003Row12 i).val]!<1000003^132 := by decide +kernel
theorem owner003Read12 : ∀i:Fin 6,pureEncode207 1000003 132 (Owner003Nat (owner003Row12 i))=Owner003LeftPack[(owner003Row12 i).val]! := by decide +kernel
#print axioms owner003Width12
#print axioms owner003Read12
end FACombo.R5.R5ActualR2072039

