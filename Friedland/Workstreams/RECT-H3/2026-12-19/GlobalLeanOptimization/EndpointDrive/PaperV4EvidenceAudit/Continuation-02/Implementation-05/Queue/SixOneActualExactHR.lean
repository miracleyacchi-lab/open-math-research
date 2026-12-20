import SixOneLiteralIntegratedM
import Mathlib.Tactic.Ring
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {L K : A → Type*} [∀ g,Fintype (L g)] [Fintype D]
    [DecidableEq D] {J : D → Type*} [∀ d,Fintype (J d)]

def literalKernelWeights (w : (d : D) → J d → ℂ) : Matrix (Sigma J) D ℂ :=
  fun q d => if h : q.1 = d then w d (cast (congrArg J h) q.2) else 0

def literalOrdinaryCorrection (owner : D → Sigma L) [DecidableEq (Sigma L)]
    (α : D → A → ℂ) : Matrix ((Sigma L × A) ⊕ (Sigma L × B)) D ℂ :=
  fun c d => c.elim (fun p => if p.1 = owner d then α d p.2 else 0) (fun _ => 0)

theorem actualSixOne_exact_hR [DecidableEq (Sigma L)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (w : (d : D) → J d → ℂ) (α : D → A → ℂ)
    (h : ∀ d g k, (∑ j, (s d j)⁻¹ * (V₀ (nb d j) g - V₀ (owner d) g) *
        Q g (y (nb d j)) k * w d j) = α d g * Q g (y (owner d)) k) :
    actualSixOneO Q y z * literalOrdinaryCorrection owner α =
      actualSixOneProjectedBC Q V₀ owner nb s y z * literalKernelWeights w := by
  ext r d
  rcases r with ⟨g,k,c⟩
  change (∑ q : (Sigma L × A) ⊕ (Sigma L × B), actualSixOneO Q y z ⟨g,(k,c)⟩ q *
    literalOrdinaryCorrection owner α q d) =
    ∑ q : Sigma J, actualSixOneProjectedBC Q V₀ owner nb s y z ⟨g,(k,c)⟩ q * literalKernelWeights w q d
  rw [Fintype.sum_sum_type]
  change (∑ q : Sigma L × A,
    ((if g=q.2 then Q g (y q.1) k * z q.1 c else 0) *
       (if q.1 = owner d then α d q.2 else 0))) +
      (∑ q : Sigma L × B,
        (ownRadialBase q.1 g * Q g (fun b => if b=q.2 then 1 else 0) k * z q.1 c) * 0) =
    ∑ q : Sigma J, ((s q.1 q.2)⁻¹ * (V₀ (nb q.1 q.2) g - V₀ (owner q.1) g) *
      Q g (y (nb q.1 q.2)) k * z (owner q.1) c) *
      (if h : q.1 = d then w d (cast (congrArg J h) q.2) else 0)
  simp only [mul_zero,Finset.sum_const_zero,add_zero]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sigma (f := fun q : Sigma J => ((s q.1 q.2)⁻¹ *
    (V₀ (nb q.1 q.2) g - V₀ (owner q.1) g) * Q g (y (nb q.1 q.2)) k *
    z (owner q.1) c) * (if h : q.1 = d then w d (cast (congrArg J h) q.2) else 0))]
  rw [Finset.sum_eq_single (owner d), Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single g]
    · simp only [if_true,dif_pos,cast_eq]
      calc
        _ = (∑ j, (s d j)⁻¹ * (V₀ (nb d j) g - V₀ (owner d) g) *
          Q g (y (nb d j)) k * w d j) * z (owner d) c := by rw [h]; ring
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  · intro d' _ hd; simp [hd]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem actualSixOne_exact_hR_of_full_kernel [DecidableEq (Sigma L)]
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (w : (d : D) → J d → ℂ) (g₁ g₂ : D → A)
    (hs : ∀ d j, s d j ≠ 0)
    (hV : ∀ d j g, V₀ (nb d j) g - V₀ (owner d) g =
      if g=g₁ d ∨ g=g₂ d then s d j else 0)
    (h₁ : ∀ d, ∃ α : ℂ, ∀ k, ∑ j, Q (g₁ d) (y (nb d j)) k * w d j =
      α * Q (g₁ d) (y (owner d)) k)
    (h₂ : ∀ d, ∃ β : ℂ, ∀ k, ∑ j, Q (g₂ d) (y (nb d j)) k * w d j =
      β * Q (g₂ d) (y (owner d)) k) :
    ∃ R, actualSixOneO Q y z * R =
      actualSixOneProjectedBC Q V₀ owner nb s y z * literalKernelWeights w := by
  classical
  choose α hα using h₁
  choose β hβ using h₂
  let corr : D → A → ℂ := fun d g => if g=g₁ d then α d else if g=g₂ d then β d else 0
  refine ⟨literalOrdinaryCorrection owner corr, actualSixOne_exact_hR Q V₀ owner nb s y z w corr ?_⟩
  intro d g k
  by_cases hg : g=g₁ d
  · subst g
    simp only [hV, true_or, if_true, corr]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (hα d k)
    rw [inv_mul_cancel₀ (hs d j), one_mul]
  · by_cases hg' : g=g₂ d
    · subst g
      simp only [hV, hg, or_true, if_true, if_false, corr]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans (hβ d k)
      rw [inv_mul_cancel₀ (hs d j), one_mul]
    · simp [hV,hg,hg',corr]
end
end RectangularH3.FirstAxes.SixOne
