import ThirdPointwiseGrid103
import checks.ThirdPointwiseMaskChunk019
import checks.ThirdPointwiseMaskChunk020
import checks.ThirdPointwiseMaskChunk021
import checks.ThirdPointwiseMaskChunk022
import checks.ThirdPointwiseMaskChunk023
import checks.ThirdPointwiseMaskChunk024
import checks.ThirdPointwiseMaskChunk025
import checks.ThirdPointwiseMaskChunk026

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def checkedIncrement106 : List Cert := batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023 ++ batch024 ++ batch025 ++ batch026

theorem checked_increment_masks106 : checkedIncrement106.all check = true := by
  simp only [checkedIncrement106,List.all_append,batch019_checked,batch020_checked,batch021_checked,batch022_checked,batch023_checked,batch024_checked,batch025_checked,batch026_checked,Bool.and_self]

theorem checked_increment_size106 : checkedIncrement106.length = 256 := by decide

theorem grid_of_checked_increment106 {u : Cert} (hu : u ∈ checkedIncrement106) :
    GridSpan u.a u.b (c u) (expected u.a u.b (c u)) :=
  grid_of_pointwise_mask103 (chunkSound checked_increment_masks106 hu)

#print axioms checked_increment_size106
#print axioms grid_of_checked_increment106
end RectangularH3.ThirdGap.Pointwise
