import StackEnd
import Even

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack

open CompleteCoverage SquareWidthAnchors

theorem even_axes (U : Entries) (a m : ℕ) (ha : 8 ≤ a)
    (he : a%2=0) (hm : a ≤ m) : BoundedSquare a m := by
  apply EvenClosure.even_all a ha he _ m hm
  intro i hi
  have g := grids U i
  rwa [hi] at g

theorem exact_of_geometry (L : Entries) (R : RestrictedHead.RestrictedOvermark) :
    H2AnchorEquivalence.H2Exact :=
  ExactAssembly.exact_of_geometry R (grids L)

end ResearchVerification.Friedland.SquareH2.DiagonalStack
