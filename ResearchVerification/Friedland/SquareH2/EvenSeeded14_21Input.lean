import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_21

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 21
  r := 115
  ks := #[16,16,16,17,16,16,18]
  outgoing := #[#[2,2,2,2,2,2],#[3,3,3,3],#[4,4,4],#[2,2,2,2],#[3,3,3,2],#[3,3,3,3,3,2],#[]]
  swaps := #[#[(97,99),(99,100)],#[],#[(184,185)],#[],#[(137,138)],#[(134,135)],#[]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_21
