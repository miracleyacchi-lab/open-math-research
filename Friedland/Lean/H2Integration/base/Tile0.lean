import TBase

namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
open Matrix SatelliteCrossCertificates

def data0 : Data 2 2 3 3 0 :=
  ⟨#[1,0,0,0,1,0,0,0,1],
    #[1,0,1,1,1,2],
    #[1,1,0,0,1,1,1,0,1],
    #[1,0,1,1,1,2],
    #[],
    #[]⟩

def trace0 : List (SparseReplay1009.Pivot 12) :=
  [⟨3,11,505⟩,⟨2,7,1⟩,⟨1,1,1⟩,⟨0,0,1⟩,⟨4,6,1⟩,⟨6,2,1⟩,⟨5,3,1⟩,⟨10,4,505⟩,⟨11,5,505⟩,⟨7,8,1008⟩,⟨8,9,2⟩,⟨9,10,1⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile0 : respects 1 1 data0 ∧ FullBasis data0 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data0 (by decide) trace0 ?_⟩
  decide +kernel

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
