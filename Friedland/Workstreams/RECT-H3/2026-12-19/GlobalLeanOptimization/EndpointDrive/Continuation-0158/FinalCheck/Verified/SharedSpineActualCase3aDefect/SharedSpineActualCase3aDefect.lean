import SharedSpineActualRawNormalTensor
import SharedSpineActualNativeAnnihilator
import ProjectedTangent
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

/-- In the original coordinates a full-column-rank conormal matrix is
the literal tangent's full row rank, hence the fixed GridSpan target. -/
theorem grid_of_original_normal_ker_bot
    {a b c r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ)
    (h : LinearMap.ker (originalNormalMatrix x y z).mulVecLin = ⊥) :
    RectangularH3.GridSpan a b c r := by
  let A := originalNormalMatrix x y z
  have hTr : tangentMatrix x y z = Aᵀ := rfl
  have hL : finrank ℂ (LinearMap.range (tangentMatrix x y z).mulVecLin) =
      finrank ℂ (RawIndex a b c → ℂ) := by
    change (tangentMatrix x y z).rank = _
    rw [hTr,Matrix.rank_transpose]
    exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp h)
  have hs := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hL)
  exact grid_of_complex (complexSpan_of_tangent_matrix x y z hs)

/-- The failure of the exact grid target forces positive dimension of
the same native contact annihilator; this is precisely ν in (4). -/
theorem actual_case3a_defect_of_no_grid
    {a b c r E : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (U : Fin r → Submodule ℂ (Vel a b))
    (hE : finrank ℂ (Pair a b ⧸ radialSpan x y) = E)
    (hNo : ¬RectangularH3.GridSpan a b c r) :
    let V (i : Fin r) := LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
    let W := LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))
    let ν := finrank ℂ W.dualAnnihilator
    0 < ν ∧ ν + finrank ℂ W = c * E := by
  classical
  let A := originalNormalMatrix x y z
  have hA : A.mulVecLin.ker ≠ ⊥ := fun h => hNo (grid_of_original_normal_ker_bot x y z h)
  obtain ⟨N,hN,hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
  have hN' : originalNormalMatrix x y z *ᵥ N = 0 := hN
  obtain ⟨T,hT,-,-⟩ := actual_raw_normal_tensor_quotient x y z N hN'
  have hTne : T ≠ 0 := by
    intro ht
    apply hN0
    funext ⟨i,j,k⟩
    have h := (hT (Pi.single k 1) (Pi.single i (Pi.single j 1))).symm
    change rawNormal N (Pi.single k 1) (Pi.single i (Pi.single j 1)) =
      T ((Pi.single k 1) ⊗ₜ[ℂ] (radialSpan x y).mkQ (Pi.single i (Pi.single j 1))) at h
    rw [ht,LinearMap.zero_apply,rawNormal_apply,Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_prod_type] at h
    have he (u : Fin a) (v : Fin b) :
        (Pi.single i (Pi.single j (1 : ℂ)) : Pair a b) u v =
          if u=i then if v=j then 1 else 0 else 0 := by
      by_cases hi : u=i <;> simp [Pi.single_apply,hi,eq_comm]
    simp_rw [he] at h
    simpa [Pi.single_apply, eq_comm] using h
  let V (i : Fin r) := LinearMap.range
    (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
  let W := LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))
  have hAnn : T ∈ W.dualAnnihilator :=
    actual_native_curry_annihilates_projected_arms x y z N hN' U T hT
  have hP : W.dualAnnihilator ≠ ⊥ := by
    intro hz
    rw [hz,Submodule.mem_bot] at hAnn
    exact hTne hAnn
  change 0 < finrank ℂ W.dualAnnihilator ∧ _ 
  refine ⟨Nat.pos_of_ne_zero (fun hn => hP (Submodule.finrank_eq_zero.mp hn)),?_⟩
  rw [add_comm,Subspace.finrank_add_finrank_dualAnnihilator_eq,
    Module.finrank_tensorProduct,Module.finrank_pi,Fintype.card_fin,hE]

#print axioms grid_of_original_normal_ker_bot
#print axioms actual_case3a_defect_of_no_grid
end RectangularH3.SharedSpine.Literal
