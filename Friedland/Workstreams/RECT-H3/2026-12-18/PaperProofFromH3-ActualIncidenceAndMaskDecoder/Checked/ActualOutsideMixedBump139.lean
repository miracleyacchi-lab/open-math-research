import ActualOutsideMixedPolynomial139

/-! A finite polynomial interpolation and orbit average. At the chosen
free-orbit mark the average has exactly the prescribed value, so it
does not destroy an already witnessed rank. -/
namespace RectangularH3.FortyEight.Mixed
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {G σ τ : Type*} [Group G] [Fintype G]

theorem finite_polynomial_bump139 (z : G → σ → ℂ)
    (hfree : ∀ g, g ≠ 1 → z g ≠ z 1) :
    ∃ p : MvPolynomial σ ℂ, eval (z 1) p = 1 ∧
      ∀ g, g ≠ 1 → eval (z g) p = 0 := by
  classical
  let T := {g : G // g ≠ 1}
  have hx (g : T) : ∃ i : σ, z 1 i ≠ z g.val i := by
    by_contra! h
    exact hfree g.val g.property (funext fun i => (h i).symm)
  choose i hi using hx
  let f (g : T) := C ((z 1 (i g) - z g.val (i g))⁻¹)
    * (X (i g) - C (z g.val (i g)))
  refine ⟨∏ g : T, f g, ?_, ?_⟩
  · rw [map_prod]
    have h (g : T) : eval (z 1) (f g) = 1 := by
      simp only [f,map_mul,map_sub,eval_C,eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hi g))
    simp [h]
  · intro g hg
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨g,hg⟩ : T)) ?_
    simp [f]

def mixedOrbitAverage139 (act : G →* Equiv.Perm σ)
    (p : MvPolynomial σ ℂ) (W : τ → MvPolynomial σ ℂ) : τ → MvPolynomial σ ℂ :=
  fun t => ∑ g : G, rename (act g) (p * W t)

theorem mixedOrbitAverage_fixed139 (act : G →* Equiv.Perm σ)
    (p : MvPolynomial σ ℂ) (W : τ → MvPolynomial σ ℂ)
    (z : σ → ℂ) (h : G) (t : τ) :
    eval (z ∘ act h) (mixedOrbitAverage139 act p W t) =
      eval z (mixedOrbitAverage139 act p W t) := by
  simp only [mixedOrbitAverage139,map_sum,eval_rename]
  have he (g : G) : (z ∘ act h) ∘ act g = z ∘ act (h*g) := by
    funext j
    simp [Function.comp_apply,map_mul]
  simp only [he]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => eval (z ∘ act g) (p * W t))

theorem mixedOrbitAverage_interpolates139 (act : G →* Equiv.Perm σ)
    (z : σ → ℂ) (hfree : ∀ g, g ≠ 1 → z ∘ act g ≠ z)
    (W : τ → MvPolynomial σ ℂ) :
    ∃ p : MvPolynomial σ ℂ,
      (∀ t, eval z (mixedOrbitAverage139 act p W t) = eval z (W t)) ∧
      (∀ z' h t, eval (z' ∘ act h) (mixedOrbitAverage139 act p W t) =
        eval z' (mixedOrbitAverage139 act p W t)) := by
  classical
  have h₁ : z ∘ act 1 = z := by simp
  have hf (g : G) (hg : g ≠ 1) : z ∘ act g ≠ z ∘ act 1 := by
    rw [h₁]; exact hfree g hg
  obtain ⟨p,hp,h0⟩ := finite_polynomial_bump139 (fun g => z ∘ act g) hf
  refine ⟨p, ?_, mixedOrbitAverage_fixed139 act p W⟩
  intro t
  simp only [mixedOrbitAverage139,map_sum,eval_rename,map_mul]
  rw [Finset.sum_eq_single 1]
  · change eval (z ∘ act 1) p * eval (z ∘ act 1) (W t) = _
    change eval (z ∘ act 1) p = 1 at hp
    rw [hp,h₁,one_mul]
  · intro g _ hg
    rw [h0 g hg,zero_mul]
  · simp

#print axioms finite_polynomial_bump139
#print axioms mixedOrbitAverage_interpolates139
end
end RectangularH3.FortyEight.Mixed
