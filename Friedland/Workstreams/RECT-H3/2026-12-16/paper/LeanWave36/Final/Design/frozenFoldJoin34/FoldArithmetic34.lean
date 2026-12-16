import FoldAssemble34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
open Double

theorem price5 (g h f : ℕ) :
    4*total 0 g h f (8*pairs g h+15) 2 + count 0 g h*L (rowsF 0 g h) (Double.cols 0 g h f) + f =
      4*(rowsF 0 g h*Double.cols 0 g h f)+4*pairs g h+2*h+18+4*((f+3)/4) := by
  have e : L (rowsF 0 g h) (Double.cols 0 g h f)=10+6*pairs g h+f := by
    unfold L rowsF Double.cols count size;omega
  rw [e]
  simp only [total,out,headCost,load,rowsF,Double.cols,count,size,pairs]
  ring

theorem price8 (g h f : ℕ) :
    4*total 1 g h f (13*pairs g h+33) 4 + count 1 g h*L (rowsF 1 g h) (Double.cols 1 g h f) + f =
      4*(rowsF 1 g h*Double.cols 1 g h f)+4*pairs g h+2*h+11+4*((f+3)/4) := by
  have e : L (rowsF 1 g h) (Double.cols 1 g h f)=17+6*pairs g h+f := by
    unfold L rowsF Double.cols count size;omega
  rw [e]
  simp only [total,out,headCost,load,rowsF,Double.cols,count,size,pairs]
  ring

#print axioms price5
#print axioms price8
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
