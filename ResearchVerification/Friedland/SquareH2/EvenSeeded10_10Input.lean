import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part0Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part1Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part2Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part3Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_10Part4Literal
import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_10

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 10
  r := 36
  ks := #[7,7,7,7,8]
  outgoing := #[#[2],#[2,2],#[2,2,2],#[2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[(45,46)],#[]] }

def data (i : Fin 5) : EvenReducedCertificate.ReducedData :=
  (![d0,d1,d2,d3,d4] : Fin 5 → EvenReducedCertificate.ReducedData) i

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_10
