import R5ActualR207Owner003PureData2039
namespace FACombo.R5.R5ActualR2072039
def owner003Row30 (i:Fin 2):Fin 32:=⟨30+i.val,by have h:=i.isLt;omega⟩
theorem owner003Width30 : ∀i:Fin 2,Owner003LeftPack[(owner003Row30 i).val]!<1000003^132 := by decide +kernel
theorem owner003Read30 : ∀i:Fin 2,pureEncode207 1000003 132 (Owner003Nat (owner003Row30 i))=Owner003LeftPack[(owner003Row30 i).val]! := by decide +kernel
#print axioms owner003Width30
#print axioms owner003Read30
end FACombo.R5.R5ActualR2072039

