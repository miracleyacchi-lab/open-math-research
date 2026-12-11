import ResearchVerification.Friedland.SquareH2.Tile039CompactShape
import ResearchVerification.Friedland.SquareH2.Tile039CompactRank
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep19
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep20
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep21
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep22
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep23
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep24
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep25
import ResearchVerification.Friedland.SquareH2.Tile039CompactDep26

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile39

private theorem depRow (i : Fin 432) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 6 3 0).symm i) u=0 := by
  let E : Fin 27 × Fin 16 ≃ Fin 432 := finProdFinEquiv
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
  · exact dep_block24 k
  · exact dep_block25 k
  · exact dep_block26 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 3 0 q) u

theorem verified : ∃ d : Data 6 8 3 0 108 1, ∃ sel : Fin 432 → Aug 6 8 3 0 108 1,
    Verified d sel 416 4 :=
  ⟨d,sel,checked d sel 416 4 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile39
