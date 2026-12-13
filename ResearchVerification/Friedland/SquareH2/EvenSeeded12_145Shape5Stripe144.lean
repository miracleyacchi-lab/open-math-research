import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape5Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe5_144 : stripeLiteral5 144 = ReducedCoverStripes.stripe 145 141 slopes5 144 := by
  decide +kernel
#print axioms stripe5_144

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
