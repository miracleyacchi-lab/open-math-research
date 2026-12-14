import TBase

namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
open Matrix SatelliteCrossCertificates

def data1 : Data 2 3 3 3 1 :=
  ⟨#[1,0,0,0,1,0,0,0,1],
    #[1,0,1,1,1,2],
    #[1,1,1,4,2,1,9,3,1],
    #[1,0,0,0,1,0,0,0,1],
    #[0,1],
    #[1,1,1]⟩

def trace1 : List (SparseReplay1009.Pivot 18) :=
  [⟨0,0,1⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨6,3,1⟩,⟨7,4,1⟩,⟨8,5,1⟩,⟨12,6,1⟩,⟨13,7,1⟩,⟨14,8,1⟩,⟨3,10,1⟩,⟨4,12,757⟩,⟨5,14,897⟩,⟨9,9,1008⟩,⟨10,11,504⟩,⟨11,13,336⟩,⟨15,15,1⟩,⟨16,16,1007⟩,⟨17,17,509⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile1 : respects 1 0 data1 ∧ FullBasis data1 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data1 (by decide) trace1 ?_⟩
  decide +kernel

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
