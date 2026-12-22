import SixOneLiteralIntegratedM
import SixOneEpsLift145
import Mathlib.Tactic.Ring
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators Matrix
noncomputable section
variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {L K : A → Type*} [∀ g, Fintype (L g)] [Fintype D]
  {J : D → Type*} [∀ d, Fintype (J d)]

theorem actualFullLocalBank_apply
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (d : D) (w : J d → ℂ) (α : A → ℂ) :
    ∃ x, (epsActual (actualSixOneO Q y z) (actualSixOneProjectedBC Q V₀ owner nb s y z)
      (actualSixOneProjectedBC Q V₁ owner nb s y z) 0).mulVec x =
    fun r => (α r.1 * Q r.1 (y (owner d)) r.2.1 +
      ∑ j, (s d j)⁻¹ * (V₀ (nb d j) r.1 - V₀ (owner d) r.1) *
        Q r.1 (y (nb d j)) r.2.1 * w j) * z (owner d) r.2.2 := by
  classical
  let a : Sigma L × A → ℂ := fun q => if q.1 = owner d then α q.2 else 0
  let b : Sigma J → ℂ := fun q => if h : q.1 = d then w (cast (congrArg J h) q.2) else 0
  refine ⟨Sum.elim (Sum.elim a 0) b,?_⟩
  rw [epsActual, zero_smul, add_zero, Matrix.fromCols_mulVec_sumElim]
  let A₀ : Matrix (ownerIndex A C K) (Sigma L × A) ℂ :=
    fun r c => if r.1=c.2 then Q r.1 (y c.1) r.2.1 * z c.1 r.2.2 else 0
  let O₀ : Matrix (ownerIndex A C K) (Sigma L × B) ℂ :=
    fun r c => ownRadialBase c.1 r.1 * Q r.1 (fun b => if b=c.2 then 1 else 0) r.2.1 * z c.1 r.2.2
  have he : (Matrix.fromCols A₀ O₀).mulVec (Sum.elim a 0) = A₀.mulVec a := by
    rw [Matrix.fromCols_mulVec_sumElim,Matrix.mulVec_zero,add_zero]
  change (Matrix.fromCols A₀ O₀).mulVec (Sum.elim a 0) +
    (actualSixOneProjectedBC Q V₀ owner nb s y z).mulVec b = _
  rw [he]
  change (fun r : Sigma (fun g : A => K g × C) => _) = _
  funext r
  change ((∑ q : Sigma L × A,
    (if r.1=q.2 then Q r.1 (y q.1) r.2.1 * z q.1 r.2.2 else 0) * a q) +
    ∑ q : Sigma J, (s q.1 q.2)⁻¹ * (V₀ (nb q.1 q.2) r.1 - V₀ (owner q.1) r.1) *
    Q r.1 (y (nb q.1 q.2)) r.2.1 * z (owner q.1) r.2.2 * b q) = _
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sigma (f := fun q : Sigma J => (s q.1 q.2)⁻¹ *
    (V₀ (nb q.1 q.2) r.1 - V₀ (owner q.1) r.1) * Q r.1 (y (nb q.1 q.2)) r.2.1 *
    z (owner q.1) r.2.2 * b q)]
  simp only [a,b]
  rw [Finset.sum_eq_single (owner d), Finset.sum_eq_single d]
  · simp only [if_true, dif_pos, cast_eq]
    rw [Finset.sum_eq_single r.1, add_mul, Finset.sum_mul]
    · simp only [if_true]
      congr 1
      · ring
      apply Finset.sum_congr rfl
      intro j _
      ring
    · intro g _ hg
      simp [Ne.symm hg]
    · simp
  · intro e _ he
    simp [he]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem actualFullThirdGenerator
    (Q : (g : A) → (B → ℂ) →ₗ[ℂ] (K g → ℂ))
    (V₀ V₁ : Sigma L → A → ℂ) (owner : D → Sigma L) (nb : (d : D) → J d → Sigma L)
    (s : (d : D) → J d → ℂ) (y : Sigma L → B → ℂ) (z : Sigma L → C → ℂ)
    (d : D) (g₁ g₂ : A)
    (hs : ∀ j, s d j ≠ 0)
    (hV : ∀ j g, V₀ (nb d j) g - V₀ (owner d) g =
      if g=g₁ ∨ g=g₂ then s d j else 0)
    (hPivot : ∀ (u : K g₁ → ℂ) (v : K g₂ → ℂ), ∃ (w : J d → ℂ) (α β : ℂ),
      (∀ k, α * Q g₁ (y (owner d)) k + ∑ j, Q g₁ (y (nb d j)) k * w j = u k) ∧
      (∀ k, β * Q g₂ (y (owner d)) k + ∑ j, Q g₂ (y (nb d j)) k * w j = v k))
    (u : K g₁ → ℂ) (v : K g₂ → ℂ) :
    ∃ x, (epsActual (actualSixOneO Q y z) (actualSixOneProjectedBC Q V₀ owner nb s y z)
      (actualSixOneProjectedBC Q V₁ owner nb s y z) 0).mulVec x =
    fun r => (if h : r.1 = g₁ then u (cast (congrArg K h) r.2.1)
      else if h : r.1 = g₂ then v (cast (congrArg K h) r.2.1) else 0) * z (owner d) r.2.2 := by
  obtain ⟨w,α,β,hu,hv⟩ := hPivot u v
  obtain ⟨x,hx⟩ := actualFullLocalBank_apply Q V₀ V₁ owner nb s y z d w
    (fun g => if g=g₁ then α else if g=g₂ then β else 0)
  refine ⟨x,hx.trans ?_⟩
  funext r
  rcases r with ⟨g,k,c⟩
  by_cases h₁ : g=g₁
  · subst g
    have hfull (j : J d) : V₀ (nb d j) g₁ - V₀ (owner d) g₁ = s d j := by
      simp [hV]
    simp only [if_true, dif_pos, cast_eq, hfull]
    congr 1
    calc
      _ = α * Q g₁ (y (owner d)) k + ∑ j, Q g₁ (y (nb d j)) k * w j := by
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [inv_mul_cancel₀ (hs j), one_mul]
      _ = _ := hu k
  · by_cases h₂ : g=g₂
    · subst g
      have hfull (j : J d) : V₀ (nb d j) g₂ - V₀ (owner d) g₂ = s d j := by
        simp [hV]
      simp only [h₁, if_false, if_true, dif_pos, cast_eq, hfull]
      congr 1
      calc
        _ = β * Q g₂ (y (owner d)) k + ∑ j, Q g₂ (y (nb d j)) k * w j := by
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          rw [inv_mul_cancel₀ (hs j), one_mul]
        _ = _ := hv k
    · have hzero (j : J d) : V₀ (nb d j) g - V₀ (owner d) g = 0 := by
        simp [hV,h₁,h₂]
      simp [hzero,h₁,h₂]
end
end RectangularH3.FirstAxes.SixOne
