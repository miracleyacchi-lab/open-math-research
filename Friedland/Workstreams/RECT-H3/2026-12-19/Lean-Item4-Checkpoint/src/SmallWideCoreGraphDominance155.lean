import SmallWideCoreArcDominance155
import SmallWideCoreSelectedGraph154

namespace RectangularH3.FortyEight.SmallWide
open Filter MvPolynomial
open scoped Topology BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p : ℕ}

private theorem graph_dual_arc155 (f : CoreArray154 n q p →ₗ[ℂ] ℂ)
    (x : ℂ → CoreArray154 n q p) (W : CoreArray154 n q p)
    (h : ∀ i j d, HasDerivAt (fun t => x t i j d) (W i j d) 0) :
    HasDerivAt (fun t => f (x t)) (f W) 0 := by
  let T : CoreArray154 n q p := fun i u d => f (coreProbe154 i u d)
  have hx : (fun t => f (x t)) = fun t => coreTrace152 T (x t) := by
    funext t
    exact core_trace_of_dual154 f (x t)
  have hW : f W = coreTrace152 T W := core_trace_of_dual154 f W
  rw [hx,hW]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun d _ => (h i j d).const_mul _

/-- Nonzero polynomials on the selected chart do not vanish on actual graph
points, once compatible quotient velocities are realized as actual selected
row graph arcs. The chart image sits in the product of complements, not
in the full ambient matrix space. -/
theorem core_graph_dominance155 (D : Blocks149 n q R p)
    (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ))
    {κ : Type*} [Fintype κ]
    (E : LinearMap.range (graphProject154 (n := n) P) ≃ₗ[ℂ] (κ → ℂ))
    (S : Set (LinearMap.range (graphProject154 (n := n) P)))
    (hsurj : Function.Surjective (graphDifferential154 D P))
    (hRealize : ∀ Q : coreVelocities154 D, ∃ x : ℂ → CoreArray154 n q p,
      x 0 = 0 ∧
      (∀ i j d, HasDerivAt (fun t => x t i j d) ((graphDifferential154 D P Q).val i j d) 0) ∧
      (∀ᶠ t : ℂ in 𝓝[≠] 0, ∃ z ∈ S, z.val = x t))
    (f : MvPolynomial κ ℂ) (hf : f ≠ 0) :
    ∃ z ∈ S, eval (E z) f ≠ 0 := by
  classical
  obtain ⟨C,hC⟩ := E.toLinearMap.exists_extend
  have hCE (z : LinearMap.range (graphProject154 (n := n) P)) : C z.val = E z :=
    DFunLike.congr_fun hC z
  have ha (v : κ → ℂ) : ∃ x : ℂ → κ → ℂ, x 0 = 0 ∧
      (∀ i, HasDerivAt (fun t => x t i) (v i) 0) ∧
      (∀ᶠ t : ℂ in 𝓝[≠] 0, x t ∈ E '' S) := by
    obtain ⟨Q,hQ⟩ := hsurj (E.symm v)
    obtain ⟨x,hx,hD,hS⟩ := hRealize Q
    refine ⟨fun t => C (x t), by simp [hx], ?_, ?_⟩
    · intro i
      let g : CoreArray154 n q p →ₗ[ℂ] ℂ := (LinearMap.proj i).comp C
      have hh := graph_dual_arc155 g x (graphDifferential154 D P Q).val hD
      change HasDerivAt (fun t => C (x t) i) (C (graphDifferential154 D P Q).val i) 0 at hh
      simpa only [hCE, hQ, E.apply_symm_apply] using hh
    · filter_upwards [hS] with t ht
      obtain ⟨z,hz,he⟩ := ht
      exact ⟨z,hz,by rw [← he,hCE]⟩
  obtain ⟨v,⟨z,hz,he⟩,hv⟩ := core_arc_dominance155 (E '' S) ha f hf
  exact ⟨z,hz,he ▸ hv⟩

#print axioms core_graph_dominance155
end
end RectangularH3.FortyEight.SmallWide
