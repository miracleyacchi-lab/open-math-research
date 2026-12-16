import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RectangularH3.Contact
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The square donor with one waste has a residual hyperplane R.
If R misses the diagnostic line, it cannot lie in the normalizing hyperplane. -/
theorem square_residual_flag (R : Submodule K V) (d : V)
    (α : V →ₗ[K] K) (ha : Function.Surjective α) (hα : α d = 0)
    (hR : finrank K R + 1 = finrank K V) (hd : d ∉ R) :
    ¬ R ≤ LinearMap.ker α := by
  intro h
  have hr := LinearMap.finrank_range_add_finrank_ker (K := K) (V := V) (V₂ := K) α
  rw [LinearMap.range_eq_top.mpr ha,finrank_top,finrank_self] at hr
  have he : finrank K R = finrank K (LinearMap.ker α) := by omega
  have heq := Submodule.eq_of_le_of_finrank_le h he.ge
  apply hd
  rw [heq]
  exact hα

/-- For normalized hyperplane equations, an explicit shear fixes the
diagnostic vector and preserves the normalizing functional. -/
def squareResidualShear (f g : V →ₗ[K] K) (d : V)
    (hf : f d = 1) (hg : g d = 1) : V ≃ₗ[K] V where
  toFun x := x + (f x - g x) • d
  invFun x := x - (f x - g x) • d
  left_inv x := by
    simp only [map_add,map_smul,smul_eq_mul,hf,hg,mul_one,add_sub_add_right_eq_sub,
      add_sub_cancel_right]
  right_inv x := by
    simp only [map_sub,map_smul,smul_eq_mul,hf,hg,mul_one,sub_sub_sub_cancel_right,
      sub_add_cancel]
  map_add' x y := by
    simp only [map_add]
    rw [add_sub_add_comm,add_smul]
    abel
  map_smul' a x := by
    simp only [RingHom.id_apply,map_smul,smul_eq_mul]
    rw [← mul_sub,smul_add,smul_smul]

omit [FiniteDimensional K V] in
theorem squareResidualShear_fixes (f g α : V →ₗ[K] K) (d : V)
    (hf : f d = 1) (hg : g d = 1) (ha : α d = 0) :
    squareResidualShear f g d hf hg d = d ∧
      (∀ x, α (squareResidualShear f g d hf hg x) = α x) ∧
      (∀ x, g (squareResidualShear f g d hf hg x) = f x) := by
  constructor
  · change d + (f d - g d) • d = d
    simp [hf,hg]
  constructor
  · intro x
    change α (x + (f x - g x) • d) = α x
    simp [ha]
  · intro x
    change g (x + (f x - g x) • d) = f x
    simp [hg]

#print axioms square_residual_flag
#print axioms squareResidualShear_fixes

theorem normalized_hyperplane_eq (R : Submodule K V) (d : V)
    (hR : finrank K R + 1 = finrank K V) (hd : d ∉ R) :
    ∃ f : V →ₗ[K] K, f d = 1 ∧ R = LinearMap.ker f := by
  obtain ⟨q,hq,hmap⟩ := R.exists_dual_map_eq_bot_of_notMem hd inferInstance
  let f := (q d)⁻¹ • q
  have hf : f d = 1 := by
    change (q d)⁻¹ * q d = 1
    exact inv_mul_cancel₀ hq
  have hs : Function.Surjective f := fun t => ⟨t • d,by rw [map_smul,hf,smul_eq_mul,mul_one]⟩
  have hk := LinearMap.finrank_range_add_finrank_ker (K := K) (V := V) (V₂ := K) f
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self] at hk
  refine ⟨f,hf,Submodule.eq_of_le_of_finrank_le ?_ (by omega)⟩
  intro x hx
  have hm : q x ∈ R.map q := ⟨x,hx,rfl⟩
  have hz : q x = 0 := by simpa [hmap] using hm
  change (q d)⁻¹ * q x = 0
  rw [hz,mul_zero]

/-- The fixed diagnostic/normalizing flag acts transitively on the
residual hyperplanes which miss the diagnostic vector. -/
theorem square_hyperplane_flag_transitive (R S : Submodule K V) (d : V)
    (α : V →ₗ[K] K) (ha : α d = 0)
    (hr : finrank K R + 1 = finrank K V) (hs : finrank K S + 1 = finrank K V)
    (hdr : d ∉ R) (hds : d ∉ S) :
    ∃ e : V ≃ₗ[K] V, e d = d ∧ (∀ x, α (e x) = α x) ∧
      R.map e.toLinearMap = S := by
  obtain ⟨f,hf,hR⟩ := normalized_hyperplane_eq R d hr hdr
  obtain ⟨g,hg,hS⟩ := normalized_hyperplane_eq S d hs hds
  let e := squareResidualShear f g d hf hg
  obtain ⟨hd,hα,hfg⟩ := squareResidualShear_fixes f g α d hf hg ha
  refine ⟨e,hd,hα,?_⟩
  rw [hR,hS]
  apply le_antisymm
  · rintro x ⟨y,hy,rfl⟩
    change g (e y) = 0
    exact (hfg y).trans hy
  · intro x hx
    obtain ⟨y,rfl⟩ := e.surjective x
    refine ⟨y,?_,rfl⟩
    change f y = 0
    exact (hfg y).symm.trans hx

#print axioms square_hyperplane_flag_transitive
end RectangularH3.Contact
