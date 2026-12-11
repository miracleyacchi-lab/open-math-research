import ResearchVerification.Friedland.SquareH2.Tile034CompactShape
import ResearchVerification.Friedland.SquareH2.Tile034CompactRank
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep19
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep20
import ResearchVerification.Friedland.SquareH2.Tile034CompactDep21

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile34

private theorem depRow (i : Fin 330) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 6 2 1).symm i) u=0 := by
  let E : Fin 22 × Fin 15 ≃ Fin 330 := finProdFinEquiv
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
  · exact dep_block20 k
  · exact dep_block21 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 2 1 q) u

theorem verified : ∃ d : Data 6 8 2 1 0 8, ∃ sel : Fin 330 → Aug 6 8 2 1 0 8,
    Verified d sel 302 0 :=
  ⟨d,sel,checked d sel 302 0 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile34
