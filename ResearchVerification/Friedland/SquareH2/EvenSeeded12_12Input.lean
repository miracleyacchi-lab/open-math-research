import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_12

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 12
  r := 51
  ks := #[8,8,9,8,9,9]
  outgoing := #[#[3,2,2],#[4,3,2],#[2,2,2,2],#[3,3,3],#[2,2,2],#[]]
  swaps := #[#[(41,43),(43,44)],#[(6,7)],#[],#[],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_12
