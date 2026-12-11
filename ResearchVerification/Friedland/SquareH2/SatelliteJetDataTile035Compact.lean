import ResearchVerification.Friedland.SquareH2.Tile035CompactShape
import ResearchVerification.Friedland.SquareH2.Tile035CompactRank
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep19
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep20
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep21
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep22
import ResearchVerification.Friedland.SquareH2.Tile035CompactDep23

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile35

private theorem depRow (i : Fin 360) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 6 2 2).symm i) u=0 := by
  let E : Fin 24 × Fin 15 ≃ Fin 360 := finProdFinEquiv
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
  · exact dep_block22 k
  · exact dep_block23 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 2 2 q) u

theorem verified : ∃ d : Data 6 8 2 2 0 13, ∃ sel : Fin 360 → Aug 6 8 2 2 0 13,
    Verified d sel 316 0 :=
  ⟨d,sel,checked d sel 316 0 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile35
