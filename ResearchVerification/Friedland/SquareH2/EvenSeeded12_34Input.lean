import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded12_34

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 12
  m := 34
  r := 178
  ks := #[29,30,29,30,30,30]
  outgoing := #[#[3,3,3,3,3,3,3],#[2,2,2,2,2,2,2,2,2],#[3,3,3,3,3,3,3,3,3,3],#[3,3,3,3,3,3],#[2,2,2,2,2,2],#[]]
  swaps := #[#[(141,142)],#[],#[],#[],#[],#[]] }

def data (i : Fin 6) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded12_34
