import PaperJetMatrix83

/-! The first jet of a support graph acts on every label, not only its pivots.
The identity is deliberately stated on actual matrix arcs; it does not assert
that arbitrary tangent directions of a flag can be realized by such arcs. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J P : Type*} [Field K] [Fintype P]

theorem support_graph_jet86
    (G : Matrix I P K[X]) (A : Matrix P J K[X]) (B : Matrix I J K[X])
    (hB : B = G * A) :
    jet1Mat83 B - jet0Mat83 G * jet1Mat83 A =
      jet1Mat83 G * jet0Mat83 A := by
  rw [hB, jet1_mul83, add_sub_cancel_right]

theorem support_graph_centered_jet86
    (G : Matrix I P K[X]) (A : Matrix P J K[X]) (B : Matrix I J K[X])
    (hB : B = G * A) (hG : jet0Mat83 G = 0) :
    jet1Mat83 B = jet1Mat83 G * jet0Mat83 A := by
  simpa [hG] using support_graph_jet86 G A B hB

#print axioms support_graph_jet86
#print axioms support_graph_centered_jet86
end RectangularH3.Paper
