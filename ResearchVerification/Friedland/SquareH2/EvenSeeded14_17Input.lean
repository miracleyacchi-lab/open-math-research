import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_17

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 17
  r := 88
  ks := #[12,13,12,13,12,13,13]
  outgoing := #[#[3,3,3],#[2,2],#[3,3,3,2,2],#[2,2,2,2],#[4,4,2],#[2,2,2,2,2,2],#[]]
  swaps := #[#[(73,76),(75,77),(77,78),(100,101)],#[(97,98)],#[],#[],#[],#[(51,52)],#[]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_17
