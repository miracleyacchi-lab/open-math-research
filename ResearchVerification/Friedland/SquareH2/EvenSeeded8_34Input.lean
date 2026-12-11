import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded8_34

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 8
  m := 34
  r := 125
  ks := #[31,31,31,32]
  outgoing := #[#[2,2,2,2,2,2,2,2],#[3,3,3,3,3,2],#[3,3,3,3,3,3,3,3],#[]]
  swaps := #[#[],#[],#[],#[]] }

def data (i : Fin 4) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded8_34
