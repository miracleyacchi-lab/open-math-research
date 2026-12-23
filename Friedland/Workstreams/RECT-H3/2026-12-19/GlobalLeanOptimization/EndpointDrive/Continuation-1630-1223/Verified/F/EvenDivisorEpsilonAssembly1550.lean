import WidthFirstOrder1302
import FourAffineGrid1520
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- The paper's two perturbations in their actual order.
The ε-divided columns are the same source kernel columns, with
ordinary image correction supplied by the prior receivers.
At ε=0 only the unscaled prior and corrected residual columns
are used. Then λ is selected by the original tangent lemma. -/
theorem epsilon_rank_assembly1550 {I J H K:Type}
    [Fintype I] [Fintype J] [Fintype H] [Fintype K]
    (M N₀ N₁:Matrix I J ℂ) (V:Matrix J H ℂ) (W C:Matrix J K ℂ)
    (hC:N₀*W=M*C)
    (hRank:Function.Surjective (Matrix.fromCols (Matrix.fromCols M (N₀*V)) (N₁*W)).mulVec) :
    ∃ ε:ℂ, ε≠0 ∧ Function.Surjective
      (Matrix.fromCols M ((N₀+ε•N₁)*(Matrix.fromCols V W))).mulVec := by
  classical
  let A:Matrix I ((J⊕H)⊕K) ℂ:=Matrix.fromCols (Matrix.fromCols M (N₀*V)) (N₀*W)
  let B:Matrix I ((J⊕H)⊕K) ℂ:=Matrix.fromCols (Matrix.fromCols (0:Matrix I J ℂ) (N₁*V)) (N₁*W)
  let U:Matrix ((J⊕H)⊕K) (J⊕H) ℂ:=Matrix.fromRows 1 0
  let Z:Matrix ((J⊕H)⊕K) K ℂ:=Matrix.fromRows (Matrix.fromRows (-C) (0:Matrix H K ℂ)) 1
  have hAU:A*U=Matrix.fromCols M (N₀*V):=by
    simp [A,U,Matrix.fromCols_mul_fromRows]
  have hAZ:A*Z=0:=by
    simp [A,Z,Matrix.fromCols_mul_fromRows,hC]
  have hBZ:B*Z=N₁*W:=by
    simp [B,Z,Matrix.fromCols_mul_fromRows]
  obtain ⟨e,he,hS⟩:=WidthStep.first_order_surjective1302 A B U Z hAZ
    (by rwa [hAU,hBZ])
  refine ⟨e,he,?_⟩
  have hEq:(A+e•B)=Matrix.fromCols (Matrix.fromCols M ((N₀+e•N₁)*V))
      ((N₀+e•N₁)*W):=by
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul]
    ext i j
    rcases j with (j|j)|j <;> simp [A,B,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr]
  rw [hEq] at hS
  rw [Matrix.mul_fromCols]
  intro y
  obtain ⟨x,hx⟩:=hS y
  refine ⟨Sum.elim (fun j=>x (.inl (.inl j)))
    (Sum.elim (fun h=>x (.inl (.inr h))) (fun k=>x (.inr k))),?_⟩
  funext i
  have hh:=congrFun hx i
  change (∑ j : (J⊕H)⊕K, (Matrix.fromCols (Matrix.fromCols M ((N₀+e•N₁)*V)) ((N₀+e•N₁)*W)) i j * x j)=y i at hh
  change (∑ j : J⊕(H⊕K), (Matrix.fromCols M (Matrix.fromCols ((N₀+e•N₁)*V) ((N₀+e•N₁)*W))) i j *
    (Sum.elim (fun j=>x (.inl (.inl j))) (Sum.elim (fun h=>x (.inl (.inr h))) (fun k=>x (.inr k)))) j)=y i
  simpa only [Fintype.sum_sum_type,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,Sum.elim_inl,Sum.elim_inr,add_assoc] using hh

/-- Use the actual affine tangent matrices from the original x,
velocity P0 and velocity P1. The only requirements are the literal
source kernel, correction by ordinary image and the limiting full rank. -/
theorem epsilon_tangent_grid1550 {a b c r:ℕ} {H K:Type}
    [Fintype H] [Fintype K]
    (x p₀ p₁:Fin r→Fin a→ℂ) (y:Fin r→Fin b→ℂ) (z:Fin r→Fin c→ℂ)
    (V:Matrix (ArmIndex a b c r) H ℂ) (W C:Matrix (ArmIndex a b c r) K ℂ)
    (hV:tangentMatrix x y z*V=0) (hW:tangentMatrix x y z*W=0)
    (hC:(tangentMatrix (fun j h=>x j h+p₀ j h) y z-tangentMatrix x y z)*W=tangentMatrix x y z*C)
    (hRank:Function.Surjective (Matrix.fromCols
      (Matrix.fromCols (tangentMatrix x y z) ((tangentMatrix (fun j h=>x j h+p₀ j h) y z-tangentMatrix x y z)*V))
      ((tangentMatrix (fun j h=>x j h+p₁ j h) y z-tangentMatrix x y z)*W)).mulVec) : GridSpan a b c r := by
  classical
  let M:=tangentMatrix x y z
  let N₀:=tangentMatrix (fun j h=>x j h+p₀ j h) y z-M
  let N₁:=tangentMatrix (fun j h=>x j h+p₁ j h) y z-M
  obtain ⟨e,he,hS⟩:=epsilon_rank_assembly1550 M N₀ N₁ V W C hC hRank
  have hKer:M*Matrix.fromCols V W=0:=by
    rw [Matrix.mul_fromCols,hV,hW]
    ext i j
    rcases j with j|j <;> rfl
  have hAff : tangentMatrix (fun j h=>x j h+(p₀ j h+e*p₁ j h)) y z-M=N₀+e•N₁:=by
    ext ⟨u,v,k⟩ ⟨i,col⟩
    rcases col with j|j
    · simp [M,N₀,N₁,tangentMatrix]
    · rcases j with j|j
      · by_cases hh:j=v
        · simp [M,N₀,N₁,tangentMatrix,hh]; ring
        · simp [M,N₀,N₁,tangentMatrix,hh]
      · by_cases hh:j=k
        · simp [M,N₀,N₁,tangentMatrix,hh]; ring
        · simp [M,N₀,N₁,tangentMatrix,hh]
  apply RectangularH3.Four.V24.tangent_affine_grid1520 x (fun j h=>p₀ j h+e*p₁ j h) y z
    (Matrix.fromCols V W) hKer
  rw [hAff]
  exact hS
#print axioms epsilon_rank_assembly1550
#print axioms epsilon_tangent_grid1550
end
end RectangularH3.EvenDivisor
