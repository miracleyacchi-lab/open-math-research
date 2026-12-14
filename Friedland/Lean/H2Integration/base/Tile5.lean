import TBase

namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
open Matrix SatelliteCrossCertificates

def data5 : Data 4 3 4 3 4 :=
  ⟨#[1,1,1,1,2,4,1,3,9,1,4,16],
    #[1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,1,0,0,0,1,1,0,0,0,1,1,1,0,0,1],
    #[1,1,1,1,4,16,1,9,81,1,16,256]⟩

def trace5 : List (SparseReplay1009.Pivot 36) :=
  [⟨0,12,1⟩,⟨3,13,1⟩,⟨6,14,1⟩,⟨9,15,1⟩,⟨13,16,1⟩,⟨16,17,1⟩,⟨19,18,1⟩,⟨22,19,1⟩,⟨26,20,1⟩,⟨29,21,1⟩,⟨32,22,1⟩,⟨35,23,1⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨4,4,1⟩,⟨5,5,1⟩,⟨7,7,1⟩,⟨8,8,1⟩,⟨10,10,1⟩,⟨11,11,1⟩,⟨12,0,1⟩,⟨15,3,505⟩,⟨18,6,673⟩,⟨21,9,757⟩,⟨14,24,1008⟩,⟨20,27,21⟩,⟨24,26,1⟩,⟨25,33,803⟩,⟨27,25,1008⟩,⟨30,28,336⟩,⟨17,29,544⟩,⟨31,30,147⟩,⟨23,31,861⟩,⟨28,32,330⟩,⟨33,34,178⟩,⟨34,35,929⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile5 : respects 0 0 data5 ∧ FullBasis data5 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data5 (by decide) trace5 ?_⟩
  decide +kernel

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
