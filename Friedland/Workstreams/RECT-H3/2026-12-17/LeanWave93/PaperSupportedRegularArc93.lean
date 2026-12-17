import PaperRegularGaleArc93
import PaperGaleAmbient84

/-! Every supported lift counted by the projection-rank theorem is an
actual velocity of a regular marked Gale arc, not a formal tangent vector
that might fail to integrate. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K I E H : Type} [Field K] [Infinite K] [Fintype I] [Fintype E] [Fintype H]
    {J : I → Type} [∀ i, Fintype (J i)]

theorem supported_regular_arc93 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G : Matrix H I K)
    (hmax : operatorMax92 L G) (hfull : G.rank = Fintype.card H)
    (f : ∀ i,L i) (hf : galeLabels83 G L f=0)
    (P : Submodule K (E → K)) (hm : ∀ i, (f i : E → K) ∈ P)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hm i⟩ : P))) = ⊤)
    (hsupport : ∀ (Q : Matrix H I K) (u : ∀ i,L i), operatorMax92 L Q →
      Q.rank = Fintype.card H → galeLabels83 Q L u=0 →
        (galeSupport92 u).rank ≤ (galeSupport92 f).rank)
    (w : galeSupported83 G P L) :
    ∃ (D : Matrix H I K) (a : (Σ i,J i) → K[X]) (d : K[X]),
      d.eval 0 ≠ 0 ∧
      (∀ t : K, galeLabels83 (G+t•D) L ((flattenBasis84 L b).symm (fun j => (a j).eval t)) = 0) ∧
      (∀ t : K, d.eval t ≠ 0 → operatorMax92 L (G+t•D) ∧
        (G+t•D).rank = Fintype.card H ∧
        ((physicalWords91 L b a).map (evalRingHom t)).rank = (galeSupport92 f).rank) ∧
      (∀ i e, (physicalWords91 L b a e i).eval 0 = (f i : E → K) e) ∧
      (∀ i e, (physicalWords91 L b a e i).derivative.eval 0 = (w.val i : E → K) e) := by
  have hy (h : H) : (-galeLabels83 G L w.val) h ∈ P :=
    P.neg_mem ((Submodule.mem_pi.mp w.property) h (Set.mem_univ h))
  obtain ⟨D,hD⟩ := actual_coefficient_onto84 P L f hm hspan (-galeLabels83 G L w.val) hy
  have hdf : galeLabels83 G L w.val+galeLabels83 D L f=0 := by rw [hD,add_neg_cancel]
  obtain ⟨a,d,hd,hK,hR,h0,h1⟩ :=
    regular_gale_support_arc93 L b G D hmax hfull f w.val hf hdf hsupport
  exact ⟨D,a,d,hd,hK,hR,h0,h1⟩

#print axioms supported_regular_arc93
end RectangularH3.Paper
