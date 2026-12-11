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

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16
