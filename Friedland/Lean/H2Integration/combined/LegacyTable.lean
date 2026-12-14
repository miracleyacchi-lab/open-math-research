import AxisTables
namespace ResearchVerification.Friedland.SquareH2.Reuse
open SquareWidthAnchors Additional
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def addresses : Array (ℕ × ℕ) := #[(23,26),(21,23),(23,24),(21,26),(22,25),(18,26),(23,23),(15,26),(20,21),(18,21),(18,28),(17,35),(19,23),(22,26),(20,20),(20,34),(14,22),(12,71),(12,45),(12,46),(14,21),(14,23),(12,70),(14,26),(12,33),(10,76),(12,25),(12,26),(16,20),(10,36),(10,77),(10,37),(12,146),(10,24),(12,34),(12,145),(8,34),(8,33),(9,41),(9,217),(11,23),(11,31),(11,60),(11,144),(13,24),(13,30),(13,36),(13,48),(13,83),(13,153),(13,781),(9,28),(9,70),(11,26),(11,36),(11,45),(11,85),(11,441),(13,23),(13,27),(13,33),(13,41),(13,55),(13,66),(13,108),(13,258)]
def atRow (i : Fin 66) := addresses[i.val]?.getD (0,0)
theorem matches_table : ∀ i, nextPair i = atRow i := by decide +kernel
def Cases := ∀ i, BoundedSquare (atRow i).1 (atRow i).2
theorem dispatch (h : Cases) (i : Fin 66) : BoundedSquare (nextPair i).1 (nextPair i).2 := by
  rw [matches_table]
  exact h i
#print axioms matches_table
#print axioms dispatch
end ResearchVerification.Friedland.SquareH2.Reuse
