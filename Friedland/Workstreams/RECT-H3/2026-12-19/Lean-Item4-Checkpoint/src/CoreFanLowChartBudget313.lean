import CoreFanExtendedLow309
import CoreFanLowDimension310
import CoreFanLowRadialBudget311

/-! The actual low-branch budget: use the physical two-arm tangent
and the actual radial quotient of the same marked configuration. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def rawRadialSpan313 (x : Arm293 a b c r → ℂ) :=
  Submodule.span ℂ (Set.range (literalRadial302 x))

def rawPairTangent313 (x : Arm293 a b c r → ℂ) (i : Fin r) :=
  range ((pairPoly300 i).map (eval x)).mulVecLin

theorem fan_nonzero_pair_open313 (e : Arm293 a b c r → σ)
    (x₀ : Fin a) (y₀ : Fin b) :
    Generic (fun u : σ → ℂ => ∀ i,
      (literalMarkOf294 (u ∘ e)).x i x₀ ≠ 0 ∧ (literalMarkOf294 (u ∘ e)).y i y₀ ≠ 0) := by
  classical
  apply generic_forall
  intro i
  refine Generic.and ⟨X (e (i,.inl x₀)), X_ne_zero _, ?_⟩
    ⟨X (e (i,.inr (.inl y₀))), X_ne_zero _, ?_⟩
  · intro u hu
    simpa [literalMarkOf294] using hu
  · intro u hu
    simpa [literalMarkOf294] using hu

theorem fan_extended_low_dimension313 (e : Arm293 a b c r → σ)
    (f : Fiber293 a b c → MvPolynomial σ ℂ) (u : σ → ℂ) (i : Fin r)
    (x₀ : Fin a) (y₀ : Fin b)
    (hx : (literalMarkOf294 (u ∘ e)).x i x₀ ≠ 0)
    (hy : (literalMarkOf294 (u ∘ e)).y i y₀ ≠ 0)
    {n m : ℕ}
    (hSize : n + m + 1 ≤ b)
    (hRadial : finrank ℂ ↥(rawRadialSpan313 (u ∘ e) ⊓ rawPairTangent313 (u ∘ e) i) ≤ 1)
    (hContact : finrank ℂ ↥((extendedContact308 e f u).map
         (rawRadialSpan313 (u ∘ e)).mkQ ⊓
       (rawPairTangent313 (u ∘ e) i).map (rawRadialSpan313 (u ∘ e)).mkQ) ≤ m) :
    n + finrank ℂ (extendedLow309 e f u i) ≤ Fintype.card (Fin b) := by
  let R := rawRadialSpan313 (u ∘ e)
  let S := extendedContact308 e f u
  let T := rawPairTangent313 (u ∘ e) i
  have hRS : R ≤ S := by unfold R S rawRadialSpan313 extendedContact308 actualContactSum302; exact le_sup_right
  have hRad : literalRadial302 (u ∘ e) i ∈ S :=
    hRS (Submodule.subset_span ⟨i,rfl⟩)
  have hD : finrank ℂ (extendedLow309 e f u i) ≤ finrank ℂ ↥(S ⊓ T) :=
    fan_literal_low_dimension310 (u ∘ e) i S hRad x₀ y₀ hx hy
  rw [Fintype.card_fin]
  exact (Nat.add_le_add_left hD n).trans (fan_radial_low_budget311 R S T hRS hContact hRadial hSize)

theorem fan_radial_offaxis_capacity313 {a b c : ℕ} (s : Strict a b c)
    (hE : L a b ≤ deficit a b c) :
    expected a b c - 1 ≤ (a-1)*(b-1) := by
  have ha : 1 ≤ a := by have := s.first; omega
  have hb : 1 ≤ b := ha.trans s.ordered₁
  have hl : 0 < L a b := by unfold L; have := s.first; have := s.ordered₁; omega
  have hr : expected a b c ≤ a*b := by
    by_contra! h
    rw [deficit,Nat.sub_eq_zero_of_le h.le] at hE
    omega
  have htot : deficit a b c + expected a b c = a*b := Nat.sub_add_cancel hr
  have he : (a-1)*(b-1) + L a b + 1 = a*b := by
    have hsum : (a-1)+(b-1) = L a b := by unfold L; omega
    rw [← hsum]
    calc
      (a-1)*(b-1)+((a-1)+(b-1))+1 = ((a-1)+1)*((b-1)+1) := by ring
      _ = a*b := by rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
  omega

#print axioms fan_nonzero_pair_open313
#print axioms fan_extended_low_dimension313
#print axioms fan_radial_offaxis_capacity313
end
end RectangularH3.FortyEight.SmallWide
