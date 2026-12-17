import JacobianJet28
import EquivariantGraph28

/-!
# Moving the conormal without introducing independent marks

For a section of the kernel of the *transpose*, relabeling permutes the
equations only. Unlike a Jacobian velocity, the conormal itself must be
unchanged. The section below passes through any prescribed incidence pair
on the maximal-rank free-orbit locus, retaining every finite family of
nonvanishing tests at that pair on a common open in the original marks.
-/
namespace RectangularH3.FortyEight.Mixed
open Matrix MvPolynomial
noncomputable section

variable {G σ I J : Type*} [Group G] [Fintype G] [Fintype I] [Fintype J]

/- The formal kernel equation gives the evaluated one for all marks. -/
omit [Fintype I] in
theorem kernel_eval (M : Matrix I J (MvPolynomial σ ℂ)) (u : J → MvPolynomial σ ℂ)
    (hu : M.mulVec u = 0) (x : σ → ℂ) :
    (M.map (eval x)).mulVec (eval x ∘ u) = 0 := by
  funext i
  have h : ∑ j, M i j * u j = 0 := congrFun hu i
  have he := congrArg (eval x) h
  simp only [map_sum, map_mul, map_zero] at he
  exact he

/-- Extend and symmetrize a moving conormal using a single weighted orbit.
    The finite test family is quantified *after* the choice of the section;
    its principal open may depend on the tests. -/
theorem invariant_conormal (M : Matrix I J (MvPolynomial σ ℂ))
    (τ : G → Equiv.Perm σ) (h1 : τ 1 = 1)
    (hτ : ∀ g h, τ (g*h) = τ g * τ h)
    (hrows : ∀ (x : σ → ℂ) g, ∃ π : Equiv.Perm I, ∀ i j,
      eval (x ∘ τ g) (M i j) = eval x (M (π i) j))
    (z : σ → ℂ) (hz : ∀ g ≠ 1, z ∘ τ g ≠ z)
    (hm : ∀ x, Gale.rankC (M.map (eval x)) ≤ Gale.rankC (M.map (eval z)))
    (v : J → ℂ) (hv : (M.map (eval z)).mulVec v = 0) (hne : v ≠ 0) :
    ∃ w : J → MvPolynomial σ ℂ, eval z ∘ w = v ∧
      (∀ x g, eval (x ∘ τ g) ∘ w = eval x ∘ w) ∧
      M.mulVec w = 0 ∧
      ∀ (n : ℕ) (f : Fin n → MvPolynomial (σ ⊕ J) ℂ),
        (∀ i, eval (Sum.elim z v) (f i) ≠ 0) →
        Contact.Generic (fun x => eval x ∘ w ≠ 0 ∧
          ∀ i, eval (Sum.elim x (eval x ∘ w)) (f i) ≠ 0) := by
  classical
  obtain ⟨D,hD,h0⟩ := orbit_delta28 τ z hz
  obtain ⟨u,hu,hug⟩ := section_at_max28 M z hm v hv
  have hk := kernel_eval M u (kernel_identity28 M u hug)
  let w := fun j => orbit_sum28 τ D (u j)
  have hwz : eval z ∘ w = v := by
    rw [← hu]
    funext j
    exact specialize_orbit28 τ h1 z D hD h0 (u j)
  refine ⟨w,hwz,(fun x g => funext (fun j => equivariant_orbit28 τ hτ D (u j) x g)), ?_, ?_⟩
  · apply kernel_identity28
    refine ⟨1,one_ne_zero,?_⟩
    intro x _
    have he : eval x ∘ w = ∑ g : G, eval (x ∘ τ g) D • (eval (x ∘ τ g) ∘ u) := by
      funext j
      simp only [Function.comp_apply, w, eval_orbit28, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [he]
    change (M.map (eval x)).mulVecLin _ = 0
    apply LinearMap.mem_ker.mp
    apply Submodule.sum_mem
    intro g _
    apply Submodule.smul_mem
    apply LinearMap.mem_ker.mpr
    funext i
    obtain ⟨π,hπ⟩ := hrows x g
    have h := congrFun (hk (x ∘ τ g)) (π.symm i)
    simp only [mulVec, dotProduct, Matrix.map_apply, hπ, Equiv.apply_symm_apply] at h
    exact h
  · intro n f hf
    have hn : Contact.Generic (fun x : σ → ℂ => eval x ∘ w ≠ 0) := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      refine ⟨w j,?_,fun x hx he => hx (congrFun he j)⟩
      intro he
      have h := congrFun hwz j
      simp only [Function.comp_apply, he, map_zero] at h
      exact hj h.symm
    apply hn.and
    apply Contact.generic_forall
    intro i
    refine ⟨bind₁ (Sum.elim X w) (f i),?_,?_⟩
    · intro he
      have h := evaluate_graph28 w z (f i)
      rw [he,map_zero,show graphValue28 w z = Sum.elim z v by rw [← hwz]; rfl] at h
      exact hf i h.symm
    · intro x hx
      rw [evaluate_graph28] at hx
      exact hx

#print axioms kernel_eval
#print axioms invariant_conormal

end
end RectangularH3.FortyEight.Mixed
