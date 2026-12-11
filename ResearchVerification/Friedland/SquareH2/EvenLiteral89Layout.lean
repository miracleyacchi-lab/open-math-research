import ResearchVerification.Friedland.SquareH2.EvenLiteralCertificate

/-! Original reduced.py data, a=8,m=9, prime 1009. The selected
minors are taken from the full actual local matrices with the
original coordinate-normalized own marks. -/
namespace ResearchVerification.Friedland.SquareH2.EvenLiteral89

open EvenLiteralCertificate SquareWidthAnchors

def layout : Layout := {
  owners := #[0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3]
  groups := #[0,1,2,3,4,5,6,6,6,9,9,9,12,13,13,13,16,16,18,19,20,20,22,22,24,25,26]
  scales := #[0,0,0,0,0,0,0,1,2,0,1,2,0,0,1,2,0,1,0,0,0,1,0,1,0,0,0] }
end ResearchVerification.Friedland.SquareH2.EvenLiteral89
