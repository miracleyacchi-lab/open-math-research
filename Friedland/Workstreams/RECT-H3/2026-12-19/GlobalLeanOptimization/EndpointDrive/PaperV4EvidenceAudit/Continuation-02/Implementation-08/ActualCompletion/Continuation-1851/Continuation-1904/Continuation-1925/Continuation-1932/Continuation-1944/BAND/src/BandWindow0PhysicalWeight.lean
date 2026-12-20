import BandWindow0PhysicalData
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 2600
set_option maxHeartbeats 2000000

theorem win0_W_physical : win0WeightBlock win0K = win0WSmall := by
  apply Matrix.ext
  intro i j
  obtain ⟨_,_,h0,h1,h2,_,_⟩ := pilot1395_geometry_input
  have hj := j.isLt
  have hd : j.val/10≤2 := by omega
  have hs : j.val/10=0 ∨ j.val/10=1 ∨ j.val/10=2 := by omega
  rcases hs with h | h | h
  · simp [win0WeightBlock,win0WSmall,h,h0]
  · simp [win0WeightBlock,win0WSmall,h,h1]
  · simp [win0WeightBlock,win0WSmall,h,h2]


#print axioms win0_W_physical
end RectangularH3.LowDeficit.BAND
