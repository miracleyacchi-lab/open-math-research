import PaperRegularGaleArc93

/-! Choose the base kernel word jointly with the genuine full coefficient
and operator rank requirements, then realize every compatible first jet
on the resulting actual rank stratum. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K I E H : Type} [Field K] [Infinite K] [Fintype I] [Fintype E] [Fintype H]
    {J : I → Type} [∀ i,Fintype (J i)]

theorem choose_regular_gale_arcs93 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (h : Fintype.card H ≤ Fintype.card I) :
    ∃ (G : Matrix H I K) (f : ∀ i,L i),
      operatorMax92 L G ∧ G.rank = Fintype.card H ∧ galeLabels83 G L f = 0 ∧
      ∀ (D : Matrix H I K) (df : ∀ i,L i), galeLabels83 G L df+galeLabels83 D L f=0 →
      ∃ (a : (Σ i,J i) → K[X]) (d : K[X]),
        d.eval 0 ≠ 0 ∧
        (∀ t : K, galeLabels83 (G+t•D) L ((flattenBasis84 L b).symm (fun j => (a j).eval t)) = 0) ∧
        (∀ t : K, d.eval t ≠ 0 → operatorMax92 L (G+t•D) ∧
          (G+t•D).rank = Fintype.card H ∧
          ((physicalWords91 L b a).map (evalRingHom t)).rank = (galeSupport92 f).rank) ∧
        (∀ i e, (physicalWords91 L b a e i).eval 0 = (f i : E → K) e) ∧
        (∀ i e, (physicalWords91 L b a e i).derivative.eval 0 = (df i : E → K) e) := by
  obtain ⟨G,f,hmax,hfull,hf,hs⟩ := regular_gale_word92 L b h
  exact ⟨G,f,hmax,hfull,hf,fun D df hdf => regular_gale_support_arc93 L b G D
    hmax hfull f df hf hdf hs⟩

#print axioms choose_regular_gale_arcs93
end RectangularH3.Paper
