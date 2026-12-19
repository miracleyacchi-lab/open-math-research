import OrbitPolynomial28
import Mathlib.Algebra.MvPolynomial.Monad

/-! Equivariantly choose free auxiliary marks by a polynomial graph
    crossing any prescribed nonempty open. The graph need not be
    dominant; it is tailored to the common open being used. -/
namespace RectangularH3.FortyEight
open MvPolynomial
noncomputable section
variable {G σ δ : Type*} [Group G] [Fintype G]

def auxiliary28 (τ : G → Equiv.Perm σ) (θ : G → Equiv.Perm δ)
    (D : MvPolynomial σ ℂ) (y : δ → ℂ) (j : δ) : MvPolynomial σ ℂ :=
  ∑ g, rename (τ g) D * C (y (θ g⁻¹ j))

theorem auxiliary_value28 (τ : G → Equiv.Perm σ) (θ : G → Equiv.Perm δ)
    (D : MvPolynomial σ ℂ) (y : δ → ℂ) (j : δ) (x : σ → ℂ) :
    eval x (auxiliary28 τ θ D y j) =
      ∑ g, eval (x ∘ τ g) D * y (θ g⁻¹ j) := by
  simp [auxiliary28,eval_rename]

theorem auxiliary_equivariant28 (τ : G → Equiv.Perm σ) (θ : G → Equiv.Perm δ)
    (hτ : ∀ g h, τ (g*h) = τ g * τ h) (hθ : ∀ g h, θ (g*h) = θ g * θ h)
    (D : MvPolynomial σ ℂ) (y : δ → ℂ) (j : δ) (x : σ → ℂ) (g : G) :
    eval (x ∘ τ g) (auxiliary28 τ θ D y j) = eval x (auxiliary28 τ θ D y (θ g j)) := by
  rw [auxiliary_value28,auxiliary_value28]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => eval (x ∘ τ h) D * y (θ h⁻¹ (θ g j)))]
  apply Finset.sum_congr rfl
  intro h _
  rw [Equiv.coe_mulLeft,hτ,← Equiv.Perm.mul_apply,← hθ,mul_inv_rev,inv_mul_cancel_right]
  rfl

theorem auxiliary_through28 (τ : G → Equiv.Perm σ) (θ : G → Equiv.Perm δ)
    (hτ : τ 1 = 1) (hθ : θ 1 = 1)
    (D : MvPolynomial σ ℂ) (y : δ → ℂ) (j : δ) (x : σ → ℂ)
    (hD : eval x D = 1) (h0 : ∀ g ≠ 1, eval (x ∘ τ g) D = 0) :
    eval x (auxiliary28 τ θ D y j) = y j := by
  rw [auxiliary_value28,Finset.sum_eq_single 1]
  · simp [hτ,hθ,hD]
  · intro g _ hg
    rw [h0 g hg,zero_mul]
  · simp

def graphValue28 (A : δ → MvPolynomial σ ℂ) (x : σ → ℂ) : σ ⊕ δ → ℂ :=
  Sum.elim x (fun j => eval x (A j))

theorem evaluate_graph28 (A : δ → MvPolynomial σ ℂ) (x : σ → ℂ)
    (p : MvPolynomial (σ ⊕ δ) ℂ) :
    eval x (bind₁ (Sum.elim X A) p) = eval (graphValue28 A x) p := by
  have eq : (fun i => eval x (Sum.elim X A i)) = graphValue28 A x := by
    funext i
    cases i with
    | inl i => exact eval_X i
    | inr j => rfl
  simpa only [aeval_eq_eval,eq] using aeval_bind₁ x (Sum.elim X A) p

theorem generic_graph28
    (τ : G → Equiv.Perm σ) (θ : G → Equiv.Perm δ)
    (hτ1 : τ 1 = 1) (hθ1 : θ 1 = 1)
    (hτ : ∀ g h, τ (g*h) = τ g * τ h) (hθ : ∀ g h, θ (g*h) = θ g * θ h)
    (hf : Contact.Generic (fun x : σ → ℂ => ∀ g ≠ 1, x ∘ τ g ≠ x))
    {P : (σ ⊕ δ → ℂ) → Prop} (hg : Contact.Generic P) :
    ∃ A : δ → MvPolynomial σ ℂ, Contact.Generic (fun x => P (graphValue28 A x)) ∧
      ∀ x g, graphValue28 A (x ∘ τ g) = graphValue28 A x ∘ Equiv.sumCongr (τ g) (θ g) := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨p,hp,hforce⟩ := hg
  have hx : Contact.Generic (fun z : σ ⊕ δ → ℂ => ∀ g ≠ 1, (z ∘ Sum.inl) ∘ τ g ≠ z ∘ Sum.inl) := by
    obtain ⟨q,hq,hf'⟩ := hf
    refine ⟨rename Sum.inl q,?_,?_⟩
    · intro he
      exact hq ((rename_injective _ Sum.inl_injective) (by simpa using he))
    · intro z hz
      apply hf'
      simpa only [eval_rename] using hz
  have hne : Contact.Generic (fun z => eval z p ≠ 0) := ⟨p,hp,fun _ h => h⟩
  obtain ⟨z,hz,hp'⟩ := (hx.and hne).nonempty
  obtain ⟨D,hD,h0⟩ := orbit_delta28 τ (z ∘ Sum.inl) hz
  let A := auxiliary28 τ θ D (z ∘ Sum.inr)
  have he : graphValue28 A (z ∘ Sum.inl) = z := by
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact auxiliary_through28 τ θ hτ1 hθ1 D (z ∘ Sum.inr) j _ hD h0
  refine ⟨A,⟨bind₁ (Sum.elim X A) p,?_,?_⟩,?_⟩
  · intro h
    have eq := evaluate_graph28 A (z ∘ Sum.inl) p
    rw [he,h,map_zero] at eq
    exact hp' eq.symm
  · intro x hx'
    apply hforce
    rwa [evaluate_graph28] at hx'
  · intro x g
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact auxiliary_equivariant28 τ θ hτ hθ _ _ j x g

#print axioms auxiliary_equivariant28
#print axioms auxiliary_through28
#print axioms evaluate_graph28
#print axioms generic_graph28
end
end RectangularH3.FortyEight
