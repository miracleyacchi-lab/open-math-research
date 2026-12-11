import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_24

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 24
  r := 103
  ks := #[20,21,20,21,21]
  outgoing := #[#[3,3,3,3,2],#[2,2,2],#[3,3,3,3,3,2],#[2,2,2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_24
