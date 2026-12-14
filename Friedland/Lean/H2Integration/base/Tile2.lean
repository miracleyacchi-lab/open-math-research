import TBase

namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
open Matrix SatelliteCrossCertificates

def data2 : Data 4 3 6 3 2 :=
  ⟨#[1,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,1,0,0,1,2,0,0,0,0,1,0,0,0,1,1,0,0,1,2],
    #[1,1,1,4,2,1,9,3,1],
    #[1,0,0,0,1,0,0,0,1],
    #[0,1,0,0,0,0,0,1],
    #[1,1,1,1,1,1]⟩

def trace2 : List (SparseReplay1009.Pivot 36) :=
  [⟨0,0,1⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨6,9,1⟩,⟨7,10,1⟩,⟨8,11,1⟩,⟨12,3,1⟩,⟨13,4,1⟩,⟨14,5,1⟩,⟨18,12,1⟩,⟨19,13,1⟩,⟨20,14,1⟩,⟨24,6,1⟩,⟨25,7,1⟩,⟨26,8,1⟩,⟨30,15,1⟩,⟨31,16,1⟩,⟨32,17,1⟩,⟨3,19,1⟩,⟨4,23,757⟩,⟨5,27,897⟩,⟨9,21,1⟩,⟨10,25,757⟩,⟨11,29,897⟩,⟨15,18,1008⟩,⟨16,22,504⟩,⟨17,26,336⟩,⟨21,20,1008⟩,⟨22,24,504⟩,⟨23,28,336⟩,⟨27,30,1⟩,⟨28,31,1007⟩,⟨29,32,509⟩,⟨33,33,1⟩,⟨34,34,1007⟩,⟨35,35,509⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile2 : respects 1 0 data2 ∧ FullBasis data2 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data2 (by decide) trace2 ?_⟩
  decide +kernel

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
