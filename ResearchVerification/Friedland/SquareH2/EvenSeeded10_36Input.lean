import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_36

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 36
  r := 162
  ks := #[32,32,33,32,33]
  outgoing := #[#[2,2,2,2,2,2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,2],#[2,2,2,2,2,2,2],#[3,3,3,3,3,3,3],#[]]
  swaps := #[#[],#[(72,73)],#[],#[],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_36
