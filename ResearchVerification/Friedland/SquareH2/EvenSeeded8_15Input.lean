import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Part0Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Part1Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Part2Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded8_15Part3Literal
import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_15

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 8
  m := 15
  r := 50
  ks := #[12,13,12,13]
  outgoing := #[#[3,3,2],#[],#[3,3,2],#[]]
  swaps := #[#[],#[],#[],#[]] }

def data (i : Fin 4) : EvenReducedCertificate.ReducedData :=
  (![d0,d1,d2,d3] : Fin 4 → EvenReducedCertificate.ReducedData) i

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_15
