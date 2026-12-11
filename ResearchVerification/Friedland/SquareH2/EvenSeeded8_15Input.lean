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

def data (i : Fin 4) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_15
