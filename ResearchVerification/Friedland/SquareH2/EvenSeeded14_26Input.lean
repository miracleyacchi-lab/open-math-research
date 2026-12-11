import ResearchVerification.Friedland.SquareH2.EvenSeededReduced

namespace ResearchVerification.Friedland.SquareH2.EvenSeeded14_26

open EvenSeededReduced SquareWidthAnchors

def plan : Plan := {
  a := 14
  m := 26
  r := 148
  ks := #[21,21,21,21,21,21,22]
  outgoing := #[#[2,2,2],#[2,2,2,2,2,2],#[2,2,2,2,2,2,2,2,2],#[3,3,3,3],#[3,3,3,3,3],#[3,3,3,3,3,3],#[]]
  swaps := #[#[],#[],#[(213,214)],#[],#[(257,258)],#[(204,205)],#[(45,46)]] }

def data (i : Fin 7) := makeData plan i.val

end ResearchVerification.Friedland.SquareH2.EvenSeeded14_26
