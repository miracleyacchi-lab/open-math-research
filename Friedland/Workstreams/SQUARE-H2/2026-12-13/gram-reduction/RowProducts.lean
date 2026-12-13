import Repeat
import Product1009

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram
open Frozen LiteralParameterGlue _root_.Friedland.Word.Multiplication
noncomputable section
local instance prTest : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem orders : ∀ i : Fin 107,
    let c:=atIndex i
    nb c.a c.h ≤ 920 ∧ nc c.a c.h ≤ 1863 := by decide +kernel

def RowTests (c : Profile) : Prop :=
  ∃ hc : 1≤c.copies, ∃ hq : c.copies ≤ c.q, ∃ P : Factors c,
    ∃ Q : Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R,
      (∀ i, test (normal (border (block c hq i))) (P i) 1=true) ∧
      test (rawTotal c hc hq P) Q 1=true

theorem of_rows (i : Fin 107) (h : RowTests (atIndex i)) : Products (atIndex i) := by
  obtain ⟨hb,he⟩ := orders i
  obtain ⟨hc,hq,P,Q,hP,hQ⟩ := h
  refine ⟨hc,hq,P,Q,fun j => ?_,?_⟩
  · exact sound _ _ _ (hb.trans (by decide)) (hP j)
  · exact sound _ _ _ (he.trans (by decide)) hQ

def AllRows : Prop := ∀ j : Fin 90, RowTests (atIndex (seed j))

theorem exact_of_rows (h : AllRows) : H2AnchorEquivalence.H2Exact :=
  exact_of_products fun j => of_rows (seed j) (h j)

end
end ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram
