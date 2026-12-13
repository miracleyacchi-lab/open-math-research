import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape0Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe0_144 : stripeLiteral0 144 = ReducedCoverStripes.stripe 146 141 slopes0 144 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe0_145 : stripeLiteral0 145 = ReducedCoverStripes.stripe 146 141 slopes0 145 := by
  decide +kernel
#print axioms stripe0_144
#print axioms stripe0_145

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
