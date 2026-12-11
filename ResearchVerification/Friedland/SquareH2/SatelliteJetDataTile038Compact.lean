import ResearchVerification.Friedland.SquareH2.Tile038CompactShape
import ResearchVerification.Friedland.SquareH2.Tile038CompactRank
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep0
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep1
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep2
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep3
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep4
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep5
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep6
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep7
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep8
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep9
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep10
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep11
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep12
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep13
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep14
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep15
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep16
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep17
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep18
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep19
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep20
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep21
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep22
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep23
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep24
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep25
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep26
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep27
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep28
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep29
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep30
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep31
import ResearchVerification.Friedland.SquareH2.Tile038CompactDep32

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile38

private theorem depRow (i : Fin 363) :
    ∀ u : Fin 9,shortProd (A d) d ((rowCode 5 3 0).symm i) u=0 := by
  let E : Fin 33 × Fin 11 ≃ Fin 363 := finProdFinEquiv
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
  · exact dep_block27 k
  · exact dep_block28 k
  · exact dep_block29 k
  · exact dep_block30 k
  · exact dep_block31 k
  · exact dep_block32 k

private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  intro q u
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 5 3 0 q) u

theorem verified : ∃ d : Data 5 5 3 0 75 7, ∃ sel : Fin 363 → Aug 5 5 3 0 75 7,
    Verified d sel 313 20 :=
  ⟨d,sel,checked d sel 313 20 trace supports stages depZero rankCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile38
