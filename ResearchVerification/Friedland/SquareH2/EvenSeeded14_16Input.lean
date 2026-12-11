import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_16

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 16
  r := 82
  ks := #[11,12,11,12,12,11,13]
  outgoing := #[#[3,3,3],#[2,2,2],#[3,3,3,3],#[2,2,2,2,2,2],#[],#[3,3,3],#[]]
  swaps := #[#[(67,71),(69,72),(71,73),(73,74)],#[(21,22)],#[],#[],#[],#[(67,71),(69,72),(71,73),(73,74)],#[(6,7)]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_16
