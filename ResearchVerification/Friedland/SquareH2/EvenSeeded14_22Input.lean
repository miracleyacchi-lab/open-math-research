import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_22

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 22
  r := 121
  ks := #[17,17,17,18,17,17,18]
  outgoing := #[#[2,2,2,2,2,2],#[3,3,3,3],#[3,3,3,3,3,3],#[2,2,2],#[3,3,3],#[3,3,3,3,3],#[]]
  swaps := #[#[(103,104)],#[],#[],#[],#[],#[(176,177)],#[(175,176)]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_22
