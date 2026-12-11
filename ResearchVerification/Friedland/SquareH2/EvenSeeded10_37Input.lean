import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_37

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 37
  r := 167
  ks := #[33,33,34,33,34]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,2],#[2,2,2,2,2,2],#[3,3,3,3,3,3,2,2],#[]]
  swaps := #[#[],#[],#[],#[],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_37
