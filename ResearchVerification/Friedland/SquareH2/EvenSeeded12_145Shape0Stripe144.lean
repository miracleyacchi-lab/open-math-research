import ResearchVerification.Friedland.SquareH2.EvenSeeded12_145Shape0Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe0_144 : stripeLiteral0 144 = ReducedCoverStripes.stripe 145 140 slopes0 144 := by
  decide +kernel
#print axioms stripe0_144

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_145
