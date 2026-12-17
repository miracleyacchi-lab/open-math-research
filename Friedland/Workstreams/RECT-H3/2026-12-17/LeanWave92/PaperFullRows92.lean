import PaperMaximalFullSupport92
import Mathlib.Data.Fin.Embedding

/-! The full coefficient-rank point needs only the physical shape inequality,
not an additional choice of a generic matrix. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K E I H : Type} [Field K] [Infinite K] [Fintype E] [Fintype I] [Fintype H]
  {J : I → Type} [∀ i, Fintype (J i)]

omit [Infinite K] [Fintype E] [∀ i, Fintype (J i)] in
theorem full_row_rank_witness92 (h : Fintype.card H ≤ Fintype.card I) :
    ∃ D : Matrix H I K, D.rank = Fintype.card H := by
  classical
  let e : H ↪ I := (Fintype.equivFin H).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin I).symm.toEmbedding)
  let D : Matrix H I K := fun i j => if e i=j then 1 else 0
  have he : D.submatrix id e = 1 := by
    ext i j
    change (if e i = e j then (1 : K) else 0) = (1 : Matrix H H K) i j
    simp [e.injective.eq_iff,Matrix.one_apply]
  have low := Matrix.rank_submatrix_le D id e
  rw [he,Matrix.rank_one] at low
  exact ⟨D,le_antisymm (Matrix.rank_le_card_height _) low⟩

theorem regular_gale_word92 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (h : Fintype.card H ≤ Fintype.card I) :
    ∃ (G : Matrix H I K) (f : ∀ i, L i),
      operatorMax92 L G ∧ G.rank = Fintype.card H ∧ galeLabels83 G L f = 0 ∧
      ∀ (D : Matrix H I K) (w : ∀ i, L i),
        operatorMax92 L D → D.rank = Fintype.card H → galeLabels83 D L w=0 →
        (wordMatrix92 L w).rank ≤ (wordMatrix92 L f).rank := by
  obtain ⟨D,hD⟩ := full_row_rank_witness92 (K:=K) h
  exact choose_maximal_full_support92 L b D hD

#print axioms regular_gale_word92
end RectangularH3.Paper
