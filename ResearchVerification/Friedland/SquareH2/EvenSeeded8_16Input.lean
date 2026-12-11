import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_16

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 8
  m := 16
  r := 54
  ks := #[13,13,14,14]
  outgoing := #[#[3,3,2],#[4,4,2,2],#[2,2,2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[]] }

def data (i : Fin 4) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_16
