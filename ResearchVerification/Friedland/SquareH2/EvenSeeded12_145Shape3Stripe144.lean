import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape3Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe3_144 : stripeLiteral3 144 = ReducedCoverStripes.stripe 145 140 slopes3 144 := by
  decide +kernel
#print axioms stripe3_144

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
