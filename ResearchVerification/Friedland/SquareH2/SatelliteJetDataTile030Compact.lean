import ResearchVerification.Friedland.SquareH2.Tile030CompactShape
import ResearchVerification.Friedland.SquareH2.Tile030CompactRank
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile030CompactDep11

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile30

private theorem depRow (i : Fin 192) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 6 1 0).symm i) u=0 := by
  let E : Fin 12 × Fin 16 ≃ Fin 192 := finProdFinEquiv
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

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 1 0 q) u

theorem verified : ∃ d : Data 6 8 1 0 0 2, ∃ sel : Fin 192 → Aug 6 8 1 0 0 2,
    Verified d sel 184 0 :=
  ⟨d,sel,checked_of_unit d sel 184 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile30
