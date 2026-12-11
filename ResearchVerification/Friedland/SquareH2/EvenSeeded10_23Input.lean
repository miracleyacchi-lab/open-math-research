import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_23

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 23
  r := 98
  ks := #[19,20,19,20,20]
  outgoing := #[#[3,3,3,3,2],#[2,2,2,2],#[3,3,3,3,3,2,2],#[2,2,2,2,2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_23
