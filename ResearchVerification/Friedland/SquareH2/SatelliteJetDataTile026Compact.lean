import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock0
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock1
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock2
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock3
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock4
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock5
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock6
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock7
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock8
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock9
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock10
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock11
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock12
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock13
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock14
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock15
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock16
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock17
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock18
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock19
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock20
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock21
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock22
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock23
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock24
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock25
import ResearchVerification.Friedland.SquareH2.Tile026PackedBlock26

namespace ResearchVerification.Friedland.SatelliteJetTemplates.Tile26
open ResearchVerification.Friedland.SquareH2.PackedProduct
open Matrix

private theorem depRow (i : Fin 297) :
    ∀ u : Fin 6,shortProd (A d) d ((rowCode 5 2 2).symm i) u=0 := by
  let E : Fin 27 × Fin 11 ≃ Fin 297 := finProdFinEquiv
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
  simpa only [Equiv.symm_apply_apply] using depRow (rowCode 5 2 2 q) u

private theorem codeRow (i : Fin 297) :
    uCode i=packNat (base 297) (fun j => (upperM i j).val) := by
  let E : Fin 27 × Fin 11 ≃ Fin 297 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact code_block0 k
  · exact code_block1 k
  · exact code_block2 k
  · exact code_block3 k
  · exact code_block4 k
  · exact code_block5 k
  · exact code_block6 k
  · exact code_block7 k
  · exact code_block8 k
  · exact code_block9 k
  · exact code_block10 k
  · exact code_block11 k
  · exact code_block12 k
  · exact code_block13 k
  · exact code_block14 k
  · exact code_block15 k
  · exact code_block16 k
  · exact code_block17 k
  · exact code_block18 k
  · exact code_block19 k
  · exact code_block20 k
  · exact code_block21 k
  · exact code_block22 k
  · exact code_block23 k
  · exact code_block24 k
  · exact code_block25 k
  · exact code_block26 k

private theorem productRow (i : Fin 297) :
    rowCheck (((minor d sel).map (Int.castRingHom (ZMod 101))).submatrix perm id)
      lowerM uCode i := by
  let E : Fin 27 × Fin 11 ≃ Fin 297 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact product_block0 k
  · exact product_block1 k
  · exact product_block2 k
  · exact product_block3 k
  · exact product_block4 k
  · exact product_block5 k
  · exact product_block6 k
  · exact product_block7 k
  · exact product_block8 k
  · exact product_block9 k
  · exact product_block10 k
  · exact product_block11 k
  · exact product_block12 k
  · exact product_block13 k
  · exact product_block14 k
  · exact product_block15 k
  · exact product_block16 k
  · exact product_block17 k
  · exact product_block18 k
  · exact product_block19 k
  · exact product_block20 k
  · exact product_block21 k
  · exact product_block22 k
  · exact product_block23 k
  · exact product_block24 k
  · exact product_block25 k
  · exact product_block26 k

private theorem upperDiag (i : Fin 297) :
    upperM i i ≠ 0 := by
  let E : Fin 27 × Fin 11 ≃ Fin 297 := finProdFinEquiv
  obtain ⟨⟨b,k⟩,hk⟩ := E.surjective i
  have hi : rowInBlock b k=i := hk
  rw [← hi]
  fin_cases b
  · exact diag_block0 k
  · exact diag_block1 k
  · exact diag_block2 k
  · exact diag_block3 k
  · exact diag_block4 k
  · exact diag_block5 k
  · exact diag_block6 k
  · exact diag_block7 k
  · exact diag_block8 k
  · exact diag_block9 k
  · exact diag_block10 k
  · exact diag_block11 k
  · exact diag_block12 k
  · exact diag_block13 k
  · exact diag_block14 k
  · exact diag_block15 k
  · exact diag_block16 k
  · exact diag_block17 k
  · exact diag_block18 k
  · exact diag_block19 k
  · exact diag_block20 k
  · exact diag_block21 k
  · exact diag_block22 k
  · exact diag_block23 k
  · exact diag_block24 k
  · exact diag_block25 k
  · exact diag_block26 k

private theorem unitCheck : IsUnit ((minor d sel).map (Int.castRingHom ℂ)) :=
  ResearchVerification.Friedland.SquareH2.PackedProduct.complex_unit (minor d sel) perm lowerM upperM uCode
    codeRow productRow (TriangularProductCertificate.lower_tri lowerData)
    upperTri (TriangularProductCertificate.lower_diag lowerData) upperDiag

theorem verified : ∃ d : Data 5 5 2 2 0 22, ∃ sel : Fin 297 → Aug 5 5 2 2 0 22,
    Verified d sel 225 0 :=
  ⟨d,sel,checked_of_unit d sel 225 0 supports stages depZero unitCheck⟩

#print axioms verified

end ResearchVerification.Friedland.SatelliteJetTemplates.Tile26
