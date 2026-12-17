import PaperGaleSupportGuard92
import PaperFullRows92

/-! Preserve literal full coefficient rank, maximal operator rank and
maximal support rank on a common principal open. Support need only
be maximal within the intersection of the first two strata. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial
variable {K I E H : Type} [Field K] [Infinite K] [Fintype I] [Fintype E] [Fintype H]
    {J : I → Type} [∀ i, Fintype (J i)]

theorem regular_gale_support_arc93 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G D : Matrix H I K)
    (hmax : operatorMax92 L G) (hfull : G.rank = Fintype.card H)
    (f df : ∀ i,L i) (hf : galeLabels83 G L f=0)
    (hdf : galeLabels83 G L df+galeLabels83 D L f=0)
    (hsupport : ∀ (Q : Matrix H I K) (u : ∀ i,L i), operatorMax92 L Q →
      Q.rank = Fintype.card H → galeLabels83 Q L u=0 →
        (galeSupport92 u).rank ≤ (galeSupport92 f).rank) :
    ∃ (a : (Σ i,J i) → K[X]) (d : K[X]),
      d.eval 0 ≠ 0 ∧
      (∀ t : K, galeLabels83 (G+t•D) L ((flattenBasis84 L b).symm (fun j => (a j).eval t)) = 0) ∧
      (∀ t : K, d.eval t ≠ 0 → operatorMax92 L (G+t•D) ∧
        (G+t•D).rank = Fintype.card H ∧
        ((physicalWords91 L b a).map (evalRingHom t)).rank = (galeSupport92 f).rank) ∧
      (∀ i e, (physicalWords91 L b a e i).eval 0 = (f i : E → K) e) ∧
      (∀ i e, (physicalWords91 L b a e i).derivative.eval 0 = (df i : E → K) e) := by
  obtain ⟨a,ha,ha0,ha1⟩ := actual_gale_arc91 L b G D hmax f df hf hdf
  let A := affineMat83 G D
  let C₁ := galePolynomial84 (fun i j => (b i j : E → K)) G D
  let F := physicalWords91 L b a
  have hA (t : K) : (A.map (evalRingHom t)) = G+t•D := affine_eval92 G D t
  have hA0 : (A.map (evalRingHom (0 : K))).rank = Fintype.card H := by
    rw [hA,zero_smul,add_zero,hfull]
  have hC (t : K) : (C₁.map (evalRingHom t)).rank =
      finrank K (LinearMap.range (galeLabels83 (G+t•D) L)) := by
    unfold C₁ galePolynomial84
    rw [affineMat_eval84, ← gale_coord_affine91, galeCoord_rank84 L b]
  have hC0 : (C₁.map (evalRingHom (0 : K))).rank =
      finrank K (LinearMap.range (galeLabels83 G L)) := by
    rw [hC,zero_smul,add_zero]
  have evEq : (fun j => (a j).eval 0) = flattenBasis84 L b f := funext ha0
  have derEq : (fun j => (a j).derivative.eval 0) = flattenBasis84 L b df := funext ha1
  have hF0 : F.map (evalRingHom (0 : K)) = galeSupport92 f := by
    change (physicalWords91 L b a).map (evalRingHom (0 : K)) = _
    rw [physicalWords_mat_eval92,evEq,LinearEquiv.symm_apply_apply]
  obtain ⟨u,hu,hu'⟩ := polynomial_rank_guard91 A 0 (fun t => by
    rw [hA0]; exact Matrix.rank_le_card_height _)
  obtain ⟨v,hv,hv'⟩ := polynomial_rank_guard91 C₁ 0 (fun t => by
    rw [hC,hC0]; exact hmax _)
  have huv : (u*v).eval 0 ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hu hv
  have full (t : K) (ht : (u*v).eval t ≠ 0) :
      operatorMax92 L (G+t•D) ∧ (G+t•D).rank = Fintype.card H := by
    rw [eval_mul,mul_ne_zero_iff] at ht
    have hcoeff := hu' t ht.1
    rw [hA,hA0] at hcoeff
    have hop := hv' t ht.2
    rw [hC,hC0] at hop
    exact ⟨fun Q => (hmax Q).trans_eq hop.symm,hcoeff⟩
  obtain ⟨d,hd,hd'⟩ := polynomial_rank_nested_guard92 F 0 (u*v) huv (fun t ht => by
    unfold F
    rw [physicalWords_mat_eval92 L b a t]
    change _ ≤ (F.map (evalRingHom (0 : K))).rank
    rw [hF0]
    exact hsupport _ _ (full t ht).1 (full t ht).2 (ha t))
  refine ⟨a,d,hd,ha,fun t ht => ?_,fun i e => ?_,fun i e => ?_⟩
  · obtain ⟨ht',hs⟩ := hd' t ht
    rw [hF0] at hs
    exact ⟨(full t ht').1,(full t ht').2,hs⟩
  · rw [physicalWord_eval91,evEq,LinearEquiv.symm_apply_apply]
  · rw [physicalWord_jet91,derEq,LinearEquiv.symm_apply_apply]

#print axioms regular_gale_support_arc93
end RectangularH3.Paper
