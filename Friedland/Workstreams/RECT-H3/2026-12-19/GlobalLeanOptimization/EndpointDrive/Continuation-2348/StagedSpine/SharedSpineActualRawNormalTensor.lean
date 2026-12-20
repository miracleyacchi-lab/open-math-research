import SharedSpineActualMaximalMark
import SharedSpineContactActualContain

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap

theorem actual_raw_normal_kills_radials {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (hN : originalNormalMatrix x y z *ᵥ N = 0)
    (e : Fin c → ℂ) :
    rawNormal N e ∈ (radialSpan x y).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  apply Submodule.span_induction (p := fun v _ => rawNormal N e v = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨s,rfl⟩
    have hrow (k : Fin c) := congrFun hN (s, Sum.inr (Sum.inr k))
    have hk (k : Fin c) :
        (∑ i : Fin a, ∑ j : Fin b, N (i,j,k) * (x s i * y s j)) = 0 := by
      have h := hrow k
      change (∑ I : RawIndex a b c,
        (if k = I.2.2 then x s I.1 * y s I.2.1 else 0) * N I) = 0 at h
      rw [Fintype.sum_prod_type] at h
      simp_rw [Fintype.sum_prod_type] at h
      simpa only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_comm] using h
    rw [rawNormal_apply,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [radial]
    have hmul (i : Fin a) (j : Fin b) (k : Fin c) :
        N (i,j,k) * (x s i * y s j * e k) =
          e k * (N (i,j,k) * (x s i * y s j)) := by ring
    simp_rw [hmul]
    have hs (i : Fin a) : (∑ j : Fin b, ∑ k : Fin c,
        e k * (N (i,j,k) * (x s i * y s j))) =
      ∑ k : Fin c, ∑ j : Fin b, e k * (N (i,j,k) * (x s i * y s j)) :=
      Finset.sum_comm
    simp_rw [hs]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hk,mul_zero,Finset.sum_const_zero]
  · exact map_zero _
  · intro u v _ _ hu hv
    rw [map_add,hu,hv,add_zero]
  · intro t v _ hv
    rw [map_smul,hv,smul_zero]

/-- The actual raw normal yields the native tensor normal in the quotient
by exactly the marked radial roster, with literal values on every original
third vector and pair representative. -/
theorem actual_raw_normal_tensor_quotient {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ) (hN : originalNormalMatrix x y z *ᵥ N = 0) :
    ∃ T : Dual ℂ ((Fin c → ℂ) ⊗[ℂ] (Pair a b ⧸ radialSpan x y)),
      (∀ e v, (TensorProduct.curry T) e ((radialSpan x y).mkQ v) = rawNormal N e v) ∧
      LinearMap.ker (TensorProduct.curry T) = LinearMap.ker (rawNormal N) ∧
      finrank ℂ (LinearMap.range (TensorProduct.curry T)) =
        finrank ℂ (LinearMap.range (rawNormal N)) := by
  let R := radialSpan x y
  let T := R.dualQuotEquivDualAnnihilator.symm.toLinearMap.comp
    ((rawNormal N).codRestrict R.dualAnnihilator
      (actual_raw_normal_kills_radials x y z N hN))
  let D := TensorProduct.lift T
  have H (e : Fin c → ℂ) (v : Pair a b) :
      (TensorProduct.curry D) e (R.mkQ v) = rawNormal N e v := by
    change T e (R.mkQ v) = _
    exact R.dualQuotEquivDualAnnihilator_symm_apply_mk
      ⟨rawNormal N e,actual_raw_normal_kills_radials x y z N hN e⟩ v
  have hker : LinearMap.ker (TensorProduct.curry D) = LinearMap.ker (rawNormal N) := by
    ext e
    simp only [LinearMap.mem_ker]
    constructor
    · intro he
      apply LinearMap.ext
      intro v
      simp only [← H, he, LinearMap.zero_apply]
    · intro he
      apply LinearMap.ext
      intro v
      obtain ⟨u,rfl⟩ := R.mkQ_surjective v
      simp only [H,he,LinearMap.zero_apply]
  refine ⟨D,H,hker,?_⟩
  have h₁ := LinearMap.finrank_range_add_finrank_ker (TensorProduct.curry D)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (rawNormal N)
  rw [hker] at h₁
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

#print axioms actual_raw_normal_tensor_quotient
end RectangularH3.SharedSpine.Literal
