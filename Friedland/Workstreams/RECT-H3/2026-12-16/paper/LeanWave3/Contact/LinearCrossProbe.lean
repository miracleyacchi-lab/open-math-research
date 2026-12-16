import ContactProbeOpen

/-! The concrete detector is applied only to coefficient matrices of
linear contact arms; no test on arbitrary functions is needed. -/
namespace RectangularH3.Contact

theorem arm_expansion {n : ℕ} {I : Type*} (A : (Fin n → ℂ) →ₗ[ℂ] (I → ℂ))
    (u : Fin n → ℂ) (i : I) : A u i = ∑ k, u k * A (Pi.single k 1) i := by
  classical
  have hv : (∑ k : Fin n, u k • Pi.single k (1:ℂ)) = u := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,Finset.sum_ite_eq]
  calc
    A u i = A (∑ k : Fin n, u k • Pi.single k (1:ℂ)) i := congrArg (fun v=>A v i) hv.symm
    _ = _ := by simp [map_sum,Finset.sum_apply]

theorem stopped_linear_cross_minors {a b : ℕ} {R I : Type*}
    (z : ProbeParams a b R) (hz : DetectsMinorCone z)
    (A : (Fin a → ℂ) →ₗ[ℂ] (I → ℂ)) (C : (Fin b → ℂ) →ₗ[ℂ] (I → ℂ))
    (stop : ∀ (r : R) (i j : I),
      A (fun k=>z (r,.inl k)) i * C (fun k=>z (r,.inr k)) j =
      A (fun k=>z (r,.inl k)) j * C (fun k=>z (r,.inr k)) i) :
    ∀ (u : Fin a → ℂ) (v : Fin b → ℂ) (i j : I),
      A u i * C v j = A u j * C v i := by
  classical
  intro u v i j
  let M : MinorVector a b := fun p =>
    A (Pi.single p.1 1) i * C (Pi.single p.2 1) j -
    A (Pi.single p.1 1) j * C (Pi.single p.2 1) i
  have hm : M ∈ minorCone a b := by
    intro p q r
    rw [Matrix.det_fin_three]
    simp [selectedMinor,M]
    ring
  have he (u : Fin a → ℂ) (v : Fin b → ℂ) :
      (∑ p : Fin a × Fin b, u p.1 * v p.2 * M p) = A u i * C v j - A u j * C v i := by
    rw [arm_expansion A u i,arm_expansion A u j,arm_expansion C v i,arm_expansion C v j]
    simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [M]
    ring
  have ht : productTest z M = 0 := by
    funext r
    change (∑ p : Fin a × Fin b, z (r,.inl p.1) * z (r,.inr p.2) * M p)=0
    rw [he (fun k => z (r,.inl k)) (fun k => z (r,.inr k)),stop r i j,sub_self]
  have hzero:= hz M hm ht
  apply sub_eq_zero.mp
  rw [← he, hzero]
  simp

#print axioms stopped_linear_cross_minors

end RectangularH3.Contact
