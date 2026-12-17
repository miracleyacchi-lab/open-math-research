import PaperGaleActualArc91
import PaperGaleWords91
import PaperNestedRankGuard92

/-! The actual affine Gale arcs can be restricted to a stratum on which
both genuine coefficient and literal support ranks stay fixed. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Matrix Polynomial BigOperators
variable {K I E H : Type} [Field K] [Infinite K]
    [Fintype I] [Fintype E] [Fintype H]
variable {J : I → Type} [∀ i,Fintype (J i)]

def galeSupport92 {L : I → Submodule K (E → K)} (f : ∀ i,L i) : Matrix E I K :=
  Matrix.of fun e i => (f i : E → K) e

omit [Infinite K] [Fintype I] [Fintype E] in
theorem physicalWords_mat_eval92 (L : I → Submodule K (E → K)) (b : ∀ i, Basis (J i) K (L i))
    (a : (Σ i,J i) → K[X]) (t : K) :
    (physicalWords91 L b a).map (evalRingHom t) =
      galeSupport92 ((flattenBasis84 L b).symm fun j => (a j).eval t) := by
  ext e i
  exact physicalWord_eval91 L b a t i e

theorem actual_gale_support_arc92 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G D : Matrix H I K)
    (hmax : ∀ Q : Matrix H I K, finrank K (LinearMap.range (galeLabels83 Q L)) ≤
      finrank K (LinearMap.range (galeLabels83 G L)))
    (f df : ∀ i,L i) (hf : galeLabels83 G L f = 0)
    (hdf : galeLabels83 G L df + galeLabels83 D L f = 0)
    (hsupport : ∀ Q : Matrix H I K,
      finrank K (LinearMap.range (galeLabels83 Q L)) = finrank K (LinearMap.range (galeLabels83 G L)) →
      ∀ u : ∀ i,L i, galeLabels83 Q L u = 0 → (galeSupport92 u).rank ≤ (galeSupport92 f).rank) :
    ∃ (a : (Σ i,J i) → K[X]) (d : K[X]),
      d.eval 0 ≠ 0 ∧
      (∀ t : K, galeLabels83 (G+t•D) L ((flattenBasis84 L b).symm (fun j => (a j).eval t)) = 0) ∧
      (∀ t : K, d.eval t ≠ 0 →
        finrank K (LinearMap.range (galeLabels83 (G+t•D) L)) =
          finrank K (LinearMap.range (galeLabels83 G L)) ∧
        ((physicalWords91 L b a).map (evalRingHom t)).rank = (galeSupport92 f).rank) ∧
      (∀ i e, (physicalWords91 L b a e i).eval 0 = (f i : E → K) e) ∧
      (∀ i e, (physicalWords91 L b a e i).derivative.eval 0 = (df i : E → K) e) := by
  obtain ⟨a,ha,ha0,ha1⟩ := actual_gale_arc91 L b G D hmax f df hf hdf
  let C₁ := galePolynomial84 (fun i j => (b i j : E → K)) G D
  let F := physicalWords91 L b a
  have hC (t : K) : (C₁.map (evalRingHom t)).rank =
      finrank K (LinearMap.range (galeLabels83 (G+t•D) L)) := by
    unfold C₁ galePolynomial84
    rw [affineMat_eval84, ← gale_coord_affine91, galeCoord_rank84 L b]
  have hC0 : (C₁.map (evalRingHom (0 : K))).rank =
      finrank K (LinearMap.range (galeLabels83 G L)) := by
    have hh : G+(0:K)•D=G := by ext i j; simp
    rw [hC,hh]
  have evEq : (fun j => (a j).eval 0) = flattenBasis84 L b f := funext ha0
  have derEq : (fun j => (a j).derivative.eval 0) = flattenBasis84 L b df := funext ha1
  have hF0 : F.map (evalRingHom (0 : K)) = galeSupport92 f := by
    change (physicalWords91 L b a).map (evalRingHom (0 : K)) = _
    rw [physicalWords_mat_eval92,evEq,LinearEquiv.symm_apply_apply]
  have hcBound (t : K) : (C₁.map (evalRingHom t)).rank ≤ (C₁.map (evalRingHom (0 : K))).rank := by
    rw [hC,hC0]
    exact hmax (G+t•D)
  have hfBound (t : K) (ht : (C₁.map (evalRingHom t)).rank = (C₁.map (evalRingHom (0 : K))).rank) :
      (F.map (evalRingHom t)).rank ≤ (F.map (evalRingHom (0 : K))).rank := by
    rw [hC,hC0] at ht
    unfold F
    rw [physicalWords_mat_eval92 L b a t]
    change _ ≤ (F.map (evalRingHom (0 : K))).rank
    rw [hF0]
    exact hsupport (G+t•D) ht _ (ha t)
  obtain ⟨d,hd,h⟩ := coefficient_support_rank_guard92 C₁ F 0 hcBound hfBound
  refine ⟨a,d,hd,ha,fun t ht => ?_,fun i e => ?_,fun i e => ?_⟩
  · have hh := h t ht
    rw [hC,hC0,hF0] at hh
    exact hh
  · rw [physicalWord_eval91,evEq,LinearEquiv.symm_apply_apply]
  · rw [physicalWord_jet91,derEq,LinearEquiv.symm_apply_apply]

#print axioms actual_gale_support_arc92
end RectangularH3.Paper
