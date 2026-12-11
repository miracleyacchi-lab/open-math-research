import ResearchVerification.Friedland.SquareH2.Tile032CompactShape
import ResearchVerification.Friedland.SquareH2.Tile032CompactRank
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile032CompactDep14

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile32

private theorem depRow (i : Fin 240) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 6 1 2).symm i) u=0 := by
  let E : Fin 15 × Fin 16 ≃ Fin 240 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact dep_block0 k
  · exact dep_block1 k
  · exact dep_block2 k
  · exact dep_block3 k
  · exact dep_block4 k
  · exact dep_block5 k
  · exact dep_block6 k
  · exact dep_block7 k
  · exact dep_block8 k
  · exact dep_block9 k
  · exact dep_block10 k
  · exact dep_block11 k
  · exact dep_block12 k
  · exact dep_block13 k
  · exact dep_block14 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 1 2 q) u

theorem verified : ∃ d : Data 6 8 1 2 0 11, ∃ sel : Fin 240 → Aug 6 8 1 2 0 11,
    Verified d sel 206 0 :=
  ⟨d,sel,checked d sel 206 0 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile32
