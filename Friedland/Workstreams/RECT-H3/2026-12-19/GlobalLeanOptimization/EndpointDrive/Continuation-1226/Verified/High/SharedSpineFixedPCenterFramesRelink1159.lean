import SharedSpineFixedPAdmissibleCenterRelink1159
import SharedSpineFixedPNormalizedSection
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.SharedSpine
open Matrix LinearMap Module
variable {K V D I : Type*} [Field K] [Fintype V] [DecidableEq V]
    [Fintype D] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 600000 in
/-- Choose actual d-dimensional full pencil-annihilator bases, with a single
right inverse for their stacked core restrictions, and exact Eq.(2).
The rank and directness inputs are precisely the tests in the admissible-center theorem. -/
theorem fixedP_center_frames {d : ℕ} (hd : Fintype.card D = d)
    (P : Matrix D V K) (lam : I → K) (A : Matrix V V K)
    (hRank : ∀ i, Function.Injective (fixedPBatchPencil P (lam i) A).mulVec)
    (hDirect : Function.Injective (fixedPDirectnessMatrix P lam A).mulVec) :
    ∃ (Z : Matrix (I × Fin d) V K) (Θ : Matrix (I × Fin d) D K)
      (E : Matrix V (I × Fin d) K), Z * E = 1 ∧
        Z * A + Θ * P = Matrix.diagonal (fun u : I × Fin d => lam u.1) * Z := by
  classical
  let M i := fixedPBatchPencil P (lam i) A
  let N i := LinearMap.ker (((M i)ᵀ).mulVecLin)
  have hn (i : I) : Module.finrank K (N i) = d := by
    have h : (M i).rank = Fintype.card V := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj
        (show Function.Injective (M i).mulVecLin from hRank i),
        Module.finrank_fintype_fun_eq_card]
    have htotal := LinearMap.finrank_range_add_finrank_ker (((M i)ᵀ).mulVecLin)
    change (M i)ᵀ.rank + Module.finrank K (N i) = _ at htotal
    rw [Matrix.rank_transpose, h, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hd] at htotal
    omega
  let b i := Module.finBasisOfFinrankEq K (N i) (hn i)
  let Z : Matrix (I × Fin d) V K := fun u v => (b u.1 u.2).val (.inl v)
  let Θ : Matrix (I × Fin d) D K := fun u v => (b u.1 u.2).val (.inr v)
  have hN (i : I) (v : Fin d) : (M i)ᵀ *ᵥ (b i v).val = 0 :=
    (b i v).property
  have hZ : Function.Injective Zᵀ.mulVec := by
    change Function.Injective Zᵀ.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    let q (i : I) : N i := ∑ l, c (i,l) • b i l
    let v : I → (V ⊕ D) → K := fun i => (q i).val
    have hq (i : I) : (M i)ᵀ *ᵥ v i = 0 := (q i).property
    have hs (j : V) : ∑ i, v i (.inl j) = 0 := by
      have hcj := congrFun hc j
      change (∑ p : I × Fin d, Z p j * c p) = 0 at hcj
      simp only [Fintype.sum_prod_type, Z] at hcj
      simp only [v, q, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [← hcj]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      exact mul_comm _ _
    have hv := (fixedPDirectnessMatrix_injective_iff P lam A).mp hDirect v hq hs
    funext ⟨i,l⟩
    have hh : q i = 0 := Subtype.ext (congrFun hv i)
    have hcoeff := (Fintype.linearIndependent_iff.mp (b i).linearIndependent)
      (fun j => c (i,j)) hh l
    exact hcoeff
  obtain ⟨E, hE⟩ := fixedP_pivot_normalized Z hZ
  refine ⟨Z,Θ,E,hE,?_⟩
  ext ⟨i,l⟩ j
  have hi := congrFun (hN i l) j
  have hs : ∑ v, ((lam i * (1 : Matrix V V K) v j) * Z (i,l) v) =
      lam i * Z (i,l) j := by
    simp [Matrix.one_apply, ite_mul, Finset.sum_ite_eq']
  simp only [M, fixedPBatchPencil, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib] at hi
  change (∑ v, A v j * Z (i,l) v) - (∑ v, lam i * (1 : Matrix V V K) v j * Z (i,l) v) +
      ∑ e, P e j * Θ (i,l) e = 0 at hi
  rw [hs, sub_add_eq_add_sub, sub_eq_zero] at hi
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
  simpa only [mul_comm (A _ _) (Z _ _), mul_comm (P _ _) (Θ _ _)] using hi

#print axioms fixedP_center_frames
end RectangularH3.SharedSpine
