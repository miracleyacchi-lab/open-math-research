import SharedSpineActualMaximalMark
import SharedSpineContactActualContain

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module

/-- The marked support form kills the literal pair arm, by the
first and second rows of the original three-arm matrix itself. -/
theorem actual_raw_normal_kills_marked_pair {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (s : Fin r) (ρ : Vel a b) :
    rawNormal N (z s) (pairD (x s) ρ.1 (y s) ρ.2) = 0 := by
  have h₁ (i : Fin a) : (∑ j : Fin b, ∑ k : Fin c, N (i,j,k) * (y s j * z s k)) = 0 := by
    have h := congrFun hN (s, Sum.inl i)
    change (∑ I : RawIndex a b c,
      (if i = I.1 then y s I.2.1 * z s I.2.2 else 0) * N I) = 0 at h
    rw [Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_prod_type] at h
    have ht (i' : Fin a) :
        (∑ j : Fin b, ∑ k : Fin c,
          (if i = i' then y s j * z s k else 0) * N (i',j,k)) =
        if i = i' then ∑ j : Fin b, ∑ k : Fin c, N (i',j,k) * (y s j * z s k) else 0 := by
      by_cases hi : i = i' <;> simp [hi,mul_comm]
    simp_rw [ht] at h
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using h
  have h₂ (j : Fin b) : (∑ i : Fin a, ∑ k : Fin c, N (i,j,k) * (x s i * z s k)) = 0 := by
    have h := congrFun hN (s, Sum.inr (Sum.inl j))
    change (∑ I : RawIndex a b c,
      (if j = I.2.1 then x s I.1 * z s I.2.2 else 0) * N I) = 0 at h
    rw [Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_prod_type] at h
    have ht (i : Fin a) (j' : Fin b) :
        (∑ k : Fin c, (if j = j' then x s i * z s k else 0) * N (i,j',k)) =
        if j = j' then ∑ k : Fin c, N (i,j',k) * (x s i * z s k) else 0 := by
      by_cases hj : j = j' <;> simp [hj,mul_comm]
    simp_rw [ht] at h
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,if_true] using h
  rw [rawNormal_apply,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsplit (i : Fin a) (j : Fin b) (k : Fin c) :
      N (i,j,k) * (pairD (x s) ρ.1 (y s) ρ.2 i j * z s k) =
        ρ.1 i * (N (i,j,k) * (y s j * z s k)) +
          ρ.2 j * (N (i,j,k) * (x s i * z s k)) := by
    unfold pairD
    ring
  simp_rw [hsplit,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ρ.2 j * ∑ k : Fin c, N (i,j,k) * (x s i * z s k))]
  simp only [← Finset.mul_sum,h₁,h₂,mul_zero,Finset.sum_const_zero,add_zero]

/-- The tensor descended from the original raw N0 is the actual
annihilator of the native projected tangent image at that same point. -/
theorem actual_native_curry_annihilates_projected_arms {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (U : Fin r → Submodule ℂ (Vel a b))
    (T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)))
    (hT : ∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N e v) :
    let V (i : Fin r) := LinearMap.range
      (((radialSpan x y).mkQ.comp (pairDLinear (x i) (y i))).comp (U i).subtype)
    T ∈ (LinearMap.range (projectedMovingArm z (fun i => (V i).subtype))).dualAnnihilator := by
  dsimp only
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨u,rfl⟩
  rw [projectedMovingArm_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨ρ,hρ⟩ := (u i).property
  change T (z i ⊗ₜ[ℂ] (u i).val) = 0
  rw [← hρ]
  change (TensorProduct.curry T) (z i) ((radialSpan x y).mkQ
    (pairD (x i) ρ.val.1 (y i) ρ.val.2)) = 0
  rw [hT]
  exact actual_raw_normal_kills_marked_pair x y z N hN i ρ.val

#print axioms actual_native_curry_annihilates_projected_arms
#print axioms actual_raw_normal_kills_marked_pair
end RectangularH3.SharedSpine.Literal
