import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_15

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 15
  r := 75
  ks := #[10,11,11,10,11,11,11]
  outgoing := #[#[3,3,3,2],#[3,3],#[2,2],#[4,4],#[3,3,2,2],#[2,2,2,2],#[]]
  swaps := #[#[(61,65),(63,66),(65,67),(67,68)],#[],#[],#[],#[],#[],#[]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_15
