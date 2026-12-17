import CenteredJoint116

/-! Passing from receiver tests with moving kernels to a common physical point.
Instead of rational bases/inverses, append the literal equations D to a
polynomial row family B. D must have full row rank at the seed, not merely
generically somewhere else. No hypothesis about rank openness of ker D. -/
namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section

variable {I J K σ : Type*} [Fintype J]

def covers (B : Matrix I J ℂ) (D : Matrix K J ℂ) : Prop :=
  ∀ t : I → ℂ, ∃ w : J → ℂ, D.mulVec w = 0 ∧ B.mulVec w = t

def augment {R : Type*} (B : Matrix I J R) (D : Matrix K J R) :
    Matrix (I ⊕ K) J R := Matrix.of (Sum.elim B D)

theorem augMul (B : Matrix I J ℂ) (D : Matrix K J ℂ) (w : J → ℂ) :
    (augment B D).mulVec w = Sum.elim (B.mulVec w) (D.mulVec w) := by
  funext i
  cases i <;> rfl

theorem augmented_iff (B : Matrix I J ℂ) (D : Matrix K J ℂ) :
    Function.Surjective (augment B D).mulVec ↔ Function.Surjective D.mulVec ∧ covers B D := by
  constructor
  · intro full
    constructor
    · intro u
      obtain ⟨w,hw⟩ := full (Sum.elim 0 u)
      rw [augMul] at hw
      exact ⟨w,funext fun j => congrFun hw (.inr j)⟩
    intro t
    obtain ⟨w,hw⟩ := full (Sum.elim t 0)
    rw [augMul] at hw
    exact ⟨w,funext fun j => congrFun hw (.inr j),funext fun j => congrFun hw (.inl j)⟩
  rintro ⟨onto,rank⟩ t
  obtain ⟨u,hu⟩ := onto (t ∘ Sum.inr)
  obtain ⟨w,hw,hw'⟩ := rank ((t ∘ Sum.inl)-B.mulVec u)
  refine ⟨w+u,?_⟩
  rw [augMul,mulVec_add,mulVec_add,hw,hu,hw',sub_add_cancel,zero_add]
  funext j
  cases j <;> rfl

omit [Fintype J] in
theorem augEval (B : Matrix I J (MvPolynomial σ ℂ)) (D : Matrix K J (MvPolynomial σ ℂ))
    (x : σ → ℂ) :
    (augment B D).map (eval x) = augment (B.map (eval x)) (D.map (eval x)) := by
  ext i j
  cases i <;> rfl

theorem chart_kernel [Fintype I] [Fintype K]
    (B : Matrix I J (MvPolynomial σ ℂ)) (D : Matrix K J (MvPolynomial σ ℂ))
    (h : ∃ x : σ → ℂ, Function.Surjective (D.map (eval x)).mulVec ∧
      covers (B.map (eval x)) (D.map (eval x))) :
    Chart (fun x : σ → ℂ => Function.Surjective (D.map (eval x)).mulVec ∧
      covers (B.map (eval x)) (D.map (eval x))) := by
  obtain ⟨x,hx⟩ := h
  have hu : Function.Surjective ((augment B D).map (eval x)).mulVec := by
    rwa [augEval,augmented_iff]
  exact (chart_surjective _ _ hu).mono fun w hw => by
    rwa [augEval,augmented_iff] at hw

/-- A common *integer* point in the original raw space. Its auxiliary
bound is not the official H3 bound, which comes only after tangent lift. -/
theorem on_integers {A : (σ → ℂ) → Prop} (h : Chart A) :
    ∃ w : σ → ℕ, A (fun i => (w i : ℂ)) := by
  obtain ⟨P,hP,hA⟩ := h
  obtain ⟨v,hv⟩ := ResearchVerification.Friedland.BoundedGrid.Grid.nonvanishing
    P P.totalDegree hP le_rfl
  exact ⟨fun i => (v i).val,hA _ hv⟩

/-- Local seeds need not agree on either y or z. The extracted common raw
tuple is even integral. This is stronger than complex open compatibility. -/
theorem common_kernel {α : Type*} [Fintype α] {I' J' K' : α → Type*}
    [∀ i, Fintype (I' i)] [∀ i, Fintype (J' i)] [∀ i, Fintype (K' i)]
    (B : ∀ i, Matrix (I' i) (J' i) (MvPolynomial σ ℂ))
    (D : ∀ i, Matrix (K' i) (J' i) (MvPolynomial σ ℂ))
    (h : ∀ i, ∃ x : σ → ℂ, Function.Surjective ((D i).map (eval x)).mulVec ∧
      covers ((B i).map (eval x)) ((D i).map (eval x)))
    {A : (σ → ℂ) → Prop} (ha : Chart A) :
    ∃ w : σ → ℕ, let v := fun j => (w j : ℂ)
                 A v ∧ ∀ i, Function.Surjective ((D i).map (eval v)).mulVec ∧
                   covers ((B i).map (eval v)) ((D i).map (eval v)) :=
  on_integers (ha.pair (Chart.all fun i => chart_kernel (B i) (D i) (h i)))

#print axioms augmented_iff
#print axioms common_kernel
end
end RectangularH3.Centered
