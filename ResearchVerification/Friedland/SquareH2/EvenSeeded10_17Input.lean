import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_17

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 17
  r := 69
  ks := #[13,14,14,14,14]
  outgoing := #[#[3,3,3,3],#[3,3,2,2],#[2,2,2,2],#[],#[]]
  swaps := #[#[],#[],#[],#[],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_17
