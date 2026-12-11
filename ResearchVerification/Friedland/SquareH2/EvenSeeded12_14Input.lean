import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_14

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 14
  r := 62
  ks := #[10,10,10,11,10,11]
  outgoing := #[#[2,2,2,2],#[3,3,2,2],#[4,4],#[2,2,2],#[3,3,2],#[]]
  swaps := #[#[(51,52)],#[],#[],#[],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_14
