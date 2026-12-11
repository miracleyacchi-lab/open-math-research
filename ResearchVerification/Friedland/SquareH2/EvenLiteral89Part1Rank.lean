import ResearchVerification.Friedland.SquareH2.EvenLiteral89Part1Input

namespace ResearchVerification.Friedland.SquareH2.EvenLiteral89

open EvenLiteralCertificate SquareWidthAnchors

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked1 : verified layout d1 1 27 9 (by decide)=true := by
  decide +kernel
end ResearchVerification.Friedland.SquareH2.EvenLiteral89
