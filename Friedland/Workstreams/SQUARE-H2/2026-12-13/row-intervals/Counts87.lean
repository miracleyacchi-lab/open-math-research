import RowBands
namespace ResearchVerification.Friedland.SquareH2.RowBands
open DiagonalStack DiagonalStack.Frozen LiteralParameterGlue
noncomputable section

def localCount (j : Fin 87) := (atIndex (index j)).copies
def rowCount (j : Fin 87) :=
  let c:=atIndex (index j)
  c.copies*nb c.a c.h+nc c.a c.h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem count : (∑ j,localCount j)=262 ∧ (∑ j,rowCount j)=131566 := by decide +kernel

theorem matrixCount : (∑ j,(localCount j+1))=349 := by
  rw [Finset.sum_add_distrib,count.1]
  simp
end
end ResearchVerification.Friedland.SquareH2.RowBands
