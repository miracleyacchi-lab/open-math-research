import PaperSimultaneousMax92

/-! Select a point on the full-coefficient/maximal-operator stratum and
then maximize the rank of its genuine kernel word on that stratum. -/
namespace RectangularH3.Paper
open Matrix Module
variable {K E I H : Type} [Field K] [Infinite K] [Fintype E] [Fintype I] [Fintype H]
  {J : I → Type} [∀ i, Fintype (J i)]

theorem choose_maximal_full_support92 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i))
    (D : Matrix H I K) (hD : D.rank = Fintype.card H) :
    ∃ (G : Matrix H I K) (f : ∀ i, L i),
      operatorMax92 L G ∧ G.rank = Fintype.card H ∧ galeLabels83 G L f = 0 ∧
      ∀ (D' : Matrix H I K) (w : ∀ i, L i),
        operatorMax92 L D' → D'.rank = Fintype.card H → galeLabels83 D' L w=0 →
        (wordMatrix92 L w).rank ≤ (wordMatrix92 L f).rank := by
  exact choose_actual_max_support92 L (fun G : Matrix H I K => G.rank = Fintype.card H)
    (max_gale_and_full_coefficient92 L b D hD)

#print axioms choose_maximal_full_support92
end RectangularH3.Paper
