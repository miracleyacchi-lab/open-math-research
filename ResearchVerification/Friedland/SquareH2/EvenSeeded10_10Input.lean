import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_10

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 10
  m := 10
  r := 36
  ks := #[7,7,7,7,8]
  outgoing := #[#[2],#[2,2],#[2,2,2],#[2,2,2,2],#[]]
  swaps := #[#[],#[],#[],#[(45,46)],#[]] }

def data (i : Fin 5) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded10_10
