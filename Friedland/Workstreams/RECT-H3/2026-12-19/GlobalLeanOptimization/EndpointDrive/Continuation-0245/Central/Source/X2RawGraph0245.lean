import X2NormalizedPivotNumerator0203
import Mathlib.LinearAlgebra.StdBasis

namespace RectangularH3.X2
open MvPolynomial
noncomputable section
variable {K σ E N R : Type*} [Field K] [Fintype E]

/-- Actual constant-coefficient coordinate split applied to the polynomial
entries of a native vector. It introduces no new free projected entries. -/
def splitPoly0245 (L : (E→K) →ₗ[K] (R→K)) (v : E → Poly0203 σ K) (r : R) :
    Poly0203 σ K := by
  classical
  exact ∑ e, C (L (Pi.single e 1) r)*v e

theorem split_poly_eval0245 (L : (E→K) →ₗ[K] (R→K)) (v : E → Poly0203 σ K)
    (x : σ→K) :
    (fun r => eval x (splitPoly0245 L v r))=L (fun e => eval x (v e)) := by
  classical
  have h : (∑ e : E, eval x (v e) • Pi.single e (1:K)) =
      (fun e => eval x (v e)) := by
    funext e
    simp [Finset.sum_apply,Pi.single_apply]
  funext r
  conv_rhs => rw [← h]
  simp [splitPoly0245,map_sum,map_smul,Finset.sum_apply,mul_comm]

variable [Fintype N] [DecidableEq N]

def rawGraphTop0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) : Matrix N N (Poly0203 σ K) :=
  Matrix.of fun n m => splitPoly0245 ((LinearMap.fst K _ _).comp S.toLinearMap) (Y m) n

def rawGraphTail0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) : Matrix R N (Poly0203 σ K) :=
  Matrix.of fun r m => splitPoly0245 ((LinearMap.snd K _ _).comp S.toLinearMap) (Y m) r

def rawGraphNumerator0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) (v : E→Poly0203 σ K) :=
  pivotQuotientNumerator0203 (rawGraphTop0245 S Y) (rawGraphTail0245 S Y)
    (splitPoly0245 ((LinearMap.fst K _ _).comp S.toLinearMap) v,
     splitPoly0245 ((LinearMap.snd K _ _).comp S.toLinearMap) v)

def evalFrame0245 (Y : N→E→Poly0203 σ K) (x : σ→K) :
    (N→K) →ₗ[K] (E→K) :=
  Fintype.linearCombination K (fun m e => eval x (Y m e))

omit [DecidableEq N] in
theorem raw_graph_top_eval0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) (x : σ→K) :
    ((rawGraphTop0245 S Y).map (eval x)).mulVecLin=frameTop0203 S (evalFrame0245 Y x) := by
  classical
  apply (Pi.basisFun K N).ext
  intro m
  rw [Pi.basisFun_apply]
  funext n
  change ((rawGraphTop0245 S Y).map (eval x)).mulVec (Pi.single m 1) n =
    (S ((evalFrame0245 Y x) (Pi.single m 1))).1 n
  rw [Matrix.mulVec_single]
  simpa [evalFrame0245, Fintype.linearCombination_apply_single,rawGraphTop0245] using
    congrFun (split_poly_eval0245 ((LinearMap.fst K _ _).comp S.toLinearMap) (Y m) x) n

omit [DecidableEq N] in
theorem raw_graph_tail_eval0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) (x : σ→K) :
    ((rawGraphTail0245 S Y).map (eval x)).mulVecLin=frameTail0203 S (evalFrame0245 Y x) := by
  classical
  apply (Pi.basisFun K N).ext
  intro m
  rw [Pi.basisFun_apply]
  funext r
  change ((rawGraphTail0245 S Y).map (eval x)).mulVec (Pi.single m 1) r =
    (S ((evalFrame0245 Y x) (Pi.single m 1))).2 r
  rw [Matrix.mulVec_single]
  simpa [evalFrame0245, Fintype.linearCombination_apply_single,rawGraphTail0245] using
    congrFun (split_poly_eval0245 ((LinearMap.snd K _ _).comp S.toLinearMap) (Y m) x) r

theorem raw_graph_top_bijective0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) (x : σ→K)
    (h : ((rawGraphTop0245 S Y).map (eval x)).det≠0) :
    Function.Bijective (frameTop0203 S (evalFrame0245 Y x)) := by
  rw [← raw_graph_top_eval0245]
  exact pivot_mulVecLin_bijective0203 _ h

theorem raw_graph_numerator_eval0245 (S : (E→K) ≃ₗ[K] (N→K) × (R→K))
    (Y : N→E→Poly0203 σ K) (v : E→Poly0203 σ K) (x : σ→K)
    (h : ((rawGraphTop0245 S Y).map (eval x)).det≠0) :
    (fun r => eval x (rawGraphNumerator0245 S Y v r)) =
      ((rawGraphTop0245 S Y).map (eval x)).det •
        actualNormalizedQuot0203 S (evalFrame0245 Y x)
          (raw_graph_top_bijective0245 S Y x h) (fun e => eval x (v e)) := by
  unfold rawGraphNumerator0245
  rw [pivot_numerator_readback0203 _ _ _ x h]
  simp only [split_poly_eval0245, raw_graph_tail_eval0245]
  have ht : pivotTopEqv0203 ((rawGraphTop0245 S Y).map (eval x)) h =
      LinearEquiv.ofBijective (frameTop0203 S (evalFrame0245 Y x))
        (raw_graph_top_bijective0245 S Y x h) := by
    ext a n
    exact congrArg (fun L : (N→K) →ₗ[K] (N→K) => L a n) (raw_graph_top_eval0245 S Y x)
  rw [ht]
  rfl

#print axioms split_poly_eval0245
#print axioms raw_graph_top_eval0245
#print axioms raw_graph_tail_eval0245
#print axioms raw_graph_numerator_eval0245
end
end RectangularH3.X2
