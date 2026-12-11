import ResearchVerification.Friedland.SquareH2.Tile031CompactShape
import ResearchVerification.Friedland.SquareH2.Tile031CompactRank
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile031CompactDep17

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile31

private theorem depRow (i : Fin 216) :
    ∀ u : Fin 3,shortProd (A d) d ((rowCode 6 1 1).symm i) u=0 := by
  let E : Fin 18 × Fin 12 ≃ Fin 216 := finProdFinEquiv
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
  · exact dep_block15 k
  · exact dep_block16 k
  · exact dep_block17 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 1 1 q) u

theorem verified : ∃ d : Data 6 8 1 1 0 6, ∃ sel : Fin 216 → Aug 6 8 1 1 0 6,
    Verified d sel 195 0 :=
  ⟨d,sel,checked_of_unit d sel 195 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile31
