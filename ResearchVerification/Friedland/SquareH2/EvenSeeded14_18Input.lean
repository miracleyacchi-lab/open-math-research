import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_18

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 18
  r := 95
  ks := #[13,13,14,13,14,13,15]
  outgoing := #[#[3,3,2,2],#[4,4,3,2],#[3,3,2],#[4,4,3],#[2,2,2,2,2,2],#[4,4,2,2],#[]]
  swaps := #[#[(79,82),(81,83),(83,84)],#[],#[],#[],#[],#[],#[(1,2)]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_18
