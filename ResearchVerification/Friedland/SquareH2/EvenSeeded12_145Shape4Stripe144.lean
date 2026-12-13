import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape4Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe4_144 : stripeLiteral4 144 = ReducedCoverStripes.stripe 145 140 slopes4 144 := by
  decide +kernel
#print axioms stripe4_144

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
