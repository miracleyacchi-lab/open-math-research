import SharedSpineActualMaximalMark
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

/-- Every literal third-to-pair covector is represented by its original
three-index coefficient array, without new restrictions on the covector. -/
theorem rawNormal_surjective_original {a b c : ℕ}
    (F : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b)) :
    ∃ N : RawIndex a b c → ℂ, rawNormal N = F := by
  classical
  let v (i : Fin a) (j : Fin b) : Pair a b :=
    Pi.single i (Pi.single j 1)
  let e (k : Fin c) : Fin c → ℂ := Pi.single k 1
  let N (I : RawIndex a b c) := F (e I.2.2) (v I.1 I.2.1)
  refine ⟨N,?_⟩
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro W
  have hU : u = ∑ k, u k • e k := by
    funext k
    simp [e,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  have hW : W = ∑ i, ∑ j, W i j • v i j := by
    funext i j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [v]
      · intro j' _ hne
        simp [v,Pi.single_eq_of_ne (Ne.symm hne)]
      · simp
    · intro i' _ hne
      apply Finset.sum_eq_zero
      intro j' _
      simp [v,Pi.single_eq_of_ne (Ne.symm hne)]
    · simp
  rw [rawNormal_apply,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  conv_rhs => rw [hU,hW]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold N
  ring

#print axioms rawNormal_surjective_original
end RectangularH3.SharedSpine.Literal
