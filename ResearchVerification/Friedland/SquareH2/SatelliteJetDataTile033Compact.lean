import ResearchVerification.Friedland.SquareH2.Tile033CompactShape
import ResearchVerification.Friedland.SquareH2.Tile033CompactRank
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile033CompactDep19

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile33

private theorem depRow (i : Fin 300) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 6 2 0).symm i) u=0 := by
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
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 6 2 0 q) u

theorem verified : ∃ d : Data 6 8 2 0 0 2, ∃ sel : Fin 300 → Aug 6 8 2 0 0 2,
    Verified d sel 288 0 :=
  ⟨d,sel,checked d sel 288 0 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile33
