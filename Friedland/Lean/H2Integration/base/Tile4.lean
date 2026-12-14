import TBase

namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
open Matrix SatelliteCrossCertificates

def data4 : Data 3 3 3 3 3 :=
  ⟨#[1,1,1,1,2,4,1,3,9],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,1,0,0,1,1,1,0,1],
    #[1,1,1,1,4,16,1,9,81]⟩

def trace4 : List (SparseReplay1009.Pivot 27) :=
  [⟨0,9,1⟩,⟨3,10,1⟩,⟨6,11,1⟩,⟨10,12,1⟩,⟨13,13,1⟩,⟨16,14,1⟩,⟨20,15,1⟩,⟨23,16,1⟩,⟨26,17,1⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨4,4,1⟩,⟨5,5,1⟩,⟨7,7,1⟩,⟨8,8,1⟩,⟨9,0,1⟩,⟨12,3,505⟩,⟨15,6,673⟩,⟨11,18,1008⟩,⟨17,21,21⟩,⟨14,24,109⟩,⟨18,20,1⟩,⟨19,19,509⟩,⟨21,22,963⟩,⟨22,23,85⟩,⟨24,25,101⟩,⟨25,26,501⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile4 : respects 0 0 data4 ∧ FullBasis data4 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data4 (by decide) trace4 ?_⟩
  decide +kernel

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
