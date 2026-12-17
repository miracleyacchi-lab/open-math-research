import ThirdPointwiseGrid103
import checks.ThirdPointwiseMaskChunk000
import checks.ThirdPointwiseMaskChunk001
import checks.ThirdPointwiseMaskChunk002
import checks.ThirdPointwiseMaskChunk003
import checks.ThirdPointwiseMaskChunk004
import checks.ThirdPointwiseMaskChunk005
import checks.ThirdPointwiseMaskChunk006
import checks.ThirdPointwiseMaskChunk007
import checks.ThirdPointwiseMaskChunk008
import checks.ThirdPointwiseMaskChunk009
import checks.ThirdPointwiseMaskChunk249

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def checkedSubset103 : List Cert := batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch249

theorem checked_subset_masks103 : checkedSubset103.all check = true := by
  simp only [checkedSubset103,List.all_append,batch000_checked,batch001_checked,batch002_checked,batch003_checked,batch004_checked,batch005_checked,batch006_checked,batch007_checked,batch008_checked,batch009_checked,batch249_checked,Bool.and_self]

theorem checked_subset_size103 : checkedSubset103.length = 347 := by decide

theorem grid_of_checked_subset103 {u : Cert} (hu : u ∈ checkedSubset103) :
    GridSpan u.a u.b (c u) (expected u.a u.b (c u)) :=
  grid_of_pointwise_mask103 (chunkSound checked_subset_masks103 hu)

#print axioms checked_subset_size103
#print axioms grid_of_checked_subset103
end RectangularH3.ThirdGap.Pointwise
