import ResearchVerification.Friedland.SquareH2.Tile037CompactShape
import ResearchVerification.Friedland.SquareH2.Tile037CompactRank
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile037CompactDep19

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile37

private theorem depRow (i : Fin 300) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 4 3 0).symm i) u=0 := by
  let E : Fin 20 × Fin 15 ≃ Fin 300 := finProdFinEquiv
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
  · exact dep_block18 k
  · exact dep_block19 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 4 3 0 q) u

theorem verified : ∃ d : Data 4 4 3 0 48 5, ∃ sel : Fin 300 → Aug 4 4 3 0 48 5,
    Verified d sel 264 12 :=
  ⟨d,sel,checked d sel 264 12 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile37
