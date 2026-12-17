import ThirdPointwiseGrid103
import checks.ThirdPointwiseMaskChunk010
import checks.ThirdPointwiseMaskChunk011
import checks.ThirdPointwiseMaskChunk012
import checks.ThirdPointwiseMaskChunk013
import checks.ThirdPointwiseMaskChunk014
import checks.ThirdPointwiseMaskChunk015
import checks.ThirdPointwiseMaskChunk016
import checks.ThirdPointwiseMaskChunk017

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def checkedIncrement104 : List Cert := batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017

theorem checked_increment_masks104 : checkedIncrement104.all check = true := by
  simp only [checkedIncrement104,List.all_append,batch010_checked,batch011_checked,batch012_checked,batch013_checked,batch014_checked,batch015_checked,batch016_checked,batch017_checked,Bool.and_self]

theorem checked_increment_size104 : checkedIncrement104.length = 256 := by decide

theorem grid_of_checked_increment104 {u : Cert} (hu : u ∈ checkedIncrement104) :
    GridSpan u.a u.b (c u) (expected u.a u.b (c u)) :=
  grid_of_pointwise_mask103 (chunkSound checked_increment_masks104 hu)

#print axioms checked_increment_size104
#print axioms grid_of_checked_increment104
end RectangularH3.ThirdGap.Pointwise
