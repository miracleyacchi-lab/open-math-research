import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_17

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 17
  r := 79
  ks := #[13,13,13,13,13,14]
  outgoing := #[#[2,2],#[2,2,2,2],#[2,2,2,2,2,2],#[3,3,2,2],#[3,3,3,2],#[]]
  swaps := #[#[],#[(3,4)],#[],#[],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_17
