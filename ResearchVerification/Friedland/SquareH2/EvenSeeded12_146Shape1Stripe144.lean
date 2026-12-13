import ResearchVerification.Friedland.SquareH2.EvenSeeded12_146Shape1Data

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
open EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe1_144 : stripeLiteral1 144 = ReducedCoverStripes.stripe 146 141 slopes1 144 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stripe1_145 : stripeLiteral1 145 = ReducedCoverStripes.stripe 146 141 slopes1 145 := by
  decide +kernel
#print axioms stripe1_144
#print axioms stripe1_145

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_146
