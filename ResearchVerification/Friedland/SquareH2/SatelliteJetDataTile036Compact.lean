import ResearchVerification.Friedland.SquareH2.Tile036CompactShape
import ResearchVerification.Friedland.SquareH2.Tile036CompactRank
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep19
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep20
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep21
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep22
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep23
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep24
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep25
import ResearchVerification.Friedland.SquareH2.Tile036CompactDep26

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile36

private theorem depRow (i : Fin 243) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 3 3 0).symm i) u=0 := by
  let E : Fin 27 × Fin 9 ≃ Fin 243 := finProdFinEquiv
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
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 3 3 0 q) u

theorem verified : ∃ d : Data 3 3 3 0 27 3, ∃ sel : Fin 243 → Aug 3 3 3 0 27 3,
    Verified d sel 219 6 :=
  ⟨d,sel,checked d sel 219 6 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile36
