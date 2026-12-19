import ContactOpen

/-! Symmetrise polynomial data over a finite group while retaining one
    prescribed specialization exactly. This is weighted orbit
    interpolation, not division by the order of the group. -/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {G σ : Type*} [Group G] [Fintype G]

theorem orbit_delta28 (τ : G → Equiv.Perm σ) (z : σ → ℂ)
    (hz : ∀ g ≠ 1, z ∘ τ g ≠ z) :
    ∃ D : MvPolynomial σ ℂ, (eval z D = 1) ∧ ∀ g ≠ 1, eval (z ∘ τ g) D = 0 := by
  classical
  have hw (g : G) : ∃ f : MvPolynomial σ ℂ,
      eval z f = 1 ∧ (g ≠ 1 → eval (z ∘ τ g) f = 0) := by
    by_cases hg : g = 1
    · refine ⟨1,map_one _,fun h => False.elim (h hg)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (hz g hg)
    refine ⟨(X i - C ((z ∘ τ g) i)) * C ((z i - (z ∘ τ g) i)⁻¹),?_,?_⟩
    · simp only [map_mul,map_sub,eval_X,eval_C]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hi))
    · intro _
      simp
  choose f hf hv using hw
  refine ⟨∏ g, f g,by simp [hf],?_⟩
  intro g hg
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ g) (hv g hg)

def orbit_sum28 (τ : G → Equiv.Perm σ) (D f : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ g, rename (τ g) (D*f)

omit [Group G] in
theorem eval_orbit28 (τ : G → Equiv.Perm σ) (D f : MvPolynomial σ ℂ)
    (z : σ → ℂ) :
    eval z (orbit_sum28 τ D f) = ∑ g, eval (z ∘ τ g) D * eval (z ∘ τ g) f := by
  simp [orbit_sum28,eval_rename]

theorem equivariant_orbit28 (τ : G → Equiv.Perm σ)
    (hm : ∀ g h, τ (g*h) = τ g * τ h)
    (D f : MvPolynomial σ ℂ) (z : σ → ℂ) (g : G) :
    eval (z ∘ τ g) (orbit_sum28 τ D f) = eval z (orbit_sum28 τ D f) := by
  rw [eval_orbit28,eval_orbit28]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => eval (z ∘ τ h) D * eval (z ∘ τ h) f)]
  apply Finset.sum_congr rfl
  intro h _
  simp only [Equiv.coe_mulLeft,hm]
  rfl

theorem specialize_orbit28 (τ : G → Equiv.Perm σ) (h1 : τ 1 = 1)
    (z : σ → ℂ) (D : MvPolynomial σ ℂ) (hD : eval z D = 1)
    (h0 : ∀ g ≠ 1, eval (z ∘ τ g) D = 0) (f : MvPolynomial σ ℂ) :
    eval z (orbit_sum28 τ D f) = eval z f := by
  rw [eval_orbit28,Finset.sum_eq_single 1]
  · simp [h1,hD]
  · intro g _ hg
    rw [h0 g hg,zero_mul]
  · simp

#print axioms orbit_delta28
#print axioms eval_orbit28
#print axioms equivariant_orbit28
#print axioms specialize_orbit28
end
end RectangularH3.FortyEight
