import TBase

namespace ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
open Matrix SatelliteCrossCertificates

def data6 : Data 5 3 5 3 5 :=
  ⟨#[1,1,1,1,2,4,1,3,9,1,4,16,1,5,25],
    #[1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,0,0,0,1,0,0,0,1],
    #[1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,1,1,1,0,0,0,1],
    #[1,1,1,1,4,16,1,9,81,1,16,256,1,25,625]⟩

def trace6 : List (SparseReplay1009.Pivot 45) :=
  [⟨0,15,1⟩,⟨3,16,1⟩,⟨6,17,1⟩,⟨9,18,1⟩,⟨12,19,1⟩,⟨16,20,1⟩,⟨19,21,1⟩,⟨22,22,1⟩,⟨25,23,1⟩,⟨28,24,1⟩,⟨32,25,1⟩,⟨35,26,1⟩,⟨38,27,1⟩,⟨41,28,1⟩,⟨44,29,1⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨4,4,1⟩,⟨5,5,1⟩,⟨7,7,1⟩,⟨8,8,1⟩,⟨10,10,1⟩,⟨11,11,1⟩,⟨13,13,1⟩,⟨14,14,1⟩,⟨15,0,1⟩,⟨18,3,505⟩,⟨21,6,673⟩,⟨24,9,757⟩,⟨27,12,202⟩,⟨17,30,1008⟩,⟨23,33,21⟩,⟨26,39,269⟩,⟨30,32,1⟩,⟨31,42,523⟩,⟨33,31,1008⟩,⟨36,34,336⟩,⟨20,35,544⟩,⟨37,38,202⟩,⟨34,43,11⟩,⟨29,44,157⟩,⟨39,36,274⟩,⟨40,37,563⟩,⟨42,40,369⟩,⟨43,41,982⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tile6 : respects 0 0 data6 ∧ FullBasis data6 := by
  refine ⟨by unfold respects; decide +kernel,full_of_trace data6 (by decide) trace6 ?_⟩
  decide +kernel

end ResearchVerification.Friedland.SquareH2.RestrictedCrossCertificates
