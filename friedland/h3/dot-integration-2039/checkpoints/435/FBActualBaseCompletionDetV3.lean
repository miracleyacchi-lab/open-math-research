import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/- The genuine common actual radial map is surjective. Complete its
   transpose to an actual full frame by a basis of the kernel of one true
   left inverse. The resulting quotient kills the same radial columns
   and is the identity on the fixed complement. No arbitrary test normals. -/
namespace RectangularH3.FBOriginalV24
open Matrix LinearMap Module
open scoped BigOperators
variable {K U R E:Type*} [Field K] [Fintype U] [Fintype R] [Fintype E]
variable [DecidableEq U] [DecidableEq R] [DecidableEq E]

/-- Reindexed genuine full frame, with explicit actual inverse rows.
    The complement's quotient block is exactly the identity. -/
theorem actual_base_completion_det (axis:U≃R⊕E)
    (Rad:Matrix R U K) (L:Matrix R U K) (C:Matrix U E K) (F:Matrix E U K)
    (hl:L*Rad.transpose=1) (hc:L*C=0) (hf:F*Rad.transpose=0) (hFC:F*C=1) :
    let M:Matrix (R⊕E) (R⊕E) K :=fun x y=>match y with
      | .inl r=>Rad r (axis.symm x)
      | .inr e=>C (axis.symm x) e
    M.det≠0 ∧ (∀e r,((F.submatrix _root_.id axis.symm)*M) e (.inl r)=0) ∧
      ((F.submatrix _root_.id axis.symm)*M).submatrix _root_.id Sum.inr=1 := by
  classical
  dsimp only
  let M:Matrix (R⊕E) (R⊕E) K:=fun x y=>match y with
    | .inl r=>Rad r (axis.symm x)
    | .inr e=>C (axis.symm x) e
  let Q:Matrix (R⊕E) (R⊕E) K:=fun y x=>match y with
    | .inl r=>L r (axis.symm x)
    | .inr e=>F e (axis.symm x)
  have lin (A:Matrix R U K) (j k:R):
      (∑x:R⊕E,A j (axis.symm x)*Rad k (axis.symm x))=(A*Rad.transpose) j k := by
    change (∑ x:R⊕E,A j (axis.symm x)*Rad k (axis.symm x)) = ∑ u:U,A j u*Rad k u
    exact Equiv.sum_comp axis.symm (fun u:U=>A j u*Rad k u)
  have rin (A:Matrix R U K) (j:R) (k:E):
      (∑x:R⊕E,A j (axis.symm x)*C (axis.symm x) k)=(A*C) j k := by
    change (∑ x:R⊕E,A j (axis.symm x)*C (axis.symm x) k) = ∑ u:U,A j u*C u k
    exact Equiv.sum_comp axis.symm (fun u:U=>A j u*C u k)
  have linF (j:E) (k:R):
      (∑x:R⊕E,F j (axis.symm x)*Rad k (axis.symm x))=(F*Rad.transpose) j k := by
    change (∑ x:R⊕E,F j (axis.symm x)*Rad k (axis.symm x)) = ∑ u:U,F j u*Rad k u
    exact Equiv.sum_comp axis.symm (fun u:U=>F j u*Rad k u)
  have rinF (j k:E):
      (∑x:R⊕E,F j (axis.symm x)*C (axis.symm x) k)=(F*C) j k := by
    change (∑ x:R⊕E,F j (axis.symm x)*C (axis.symm x) k) = ∑ u:U,F j u*C u k
    exact Equiv.sum_comp axis.symm (fun u:U=>F j u*C u k)
  have inv:Q*M=1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change (∑x:R⊕E,L i (axis.symm x)*Rad j (axis.symm x))=_
      rw [lin,hl]
      simp [Matrix.one_apply]
    · change (∑x:R⊕E,L i (axis.symm x)*C (axis.symm x) j)=_
      rw [rin,hc]
      simp [Matrix.one_apply]
    · change (∑x:R⊕E,F i (axis.symm x)*Rad j (axis.symm x))=_
      rw [linF,hf]
      simp [Matrix.one_apply]
    · change (∑x:R⊕E,F i (axis.symm x)*C (axis.symm x) j)=_
      rw [rinF,hFC]
      simp [Matrix.one_apply]
  refine ⟨?_,?_,?_⟩
  · intro h
    have t:=congrArg Matrix.det inv
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at t
    exact zero_ne_one t
  · intro e r
    change (∑x:R⊕E,F e (axis.symm x)*Rad r (axis.symm x))=0
    rw [linF,hf]
    rfl
  · ext e j
    change (∑x:R⊕E,F e (axis.symm x)*C (axis.symm x) j)=_
    rw [rinF,hFC]

#print axioms actual_base_completion_det
end RectangularH3.FBOriginalV24
