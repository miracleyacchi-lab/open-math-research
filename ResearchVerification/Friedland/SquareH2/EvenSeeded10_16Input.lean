import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part0Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part1Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part2Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3Literal
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part4Literal
import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 16
  r := 64
  ks := #[12,13,13,13,13]
  outgoing := #[#[3,3,3,3],#[3,3,3],#[2,2,2,2,2,2],#[2,2,2],#[]]
  swaps := #[#[],#[],#[],#[],#[]] }

def data (i : Fin 5) : EvenReducedCertificate.ReducedData :=
  (![d0,d1,d2,d3,d4] : Fin 5 → EvenReducedCertificate.ReducedData) i

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
