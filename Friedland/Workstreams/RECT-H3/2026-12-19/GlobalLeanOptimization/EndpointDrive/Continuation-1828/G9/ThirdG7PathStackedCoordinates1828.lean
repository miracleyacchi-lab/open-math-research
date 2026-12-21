import ThirdG7RationalCentreTransport1759
import ThirdG7RawFactorReadback1759

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
variable {K P N : Type*} [Field K] [Fintype P] [Fintype N] [DecidableEq P]
  {m : ℕ}

noncomputable def g7RationalRepresentativeFill (d : MvPolynomial (Fin m) K)
    (A : Matrix P N (Localization.Away d)) (c : P ↪ N)
    (v : P → Localization.Away d) (w : {j // j ∉ Set.range c} → Localization.Away d) :
    N → Localization.Away d := by
  classical
  let e := centrePivotPartition c c.injective
  let A₀ := A.submatrix id c
  let A₁ : Matrix P {j // j ∉ Set.range c} (Localization.Away d) := A.submatrix id Subtype.val
  exact Sum.elim (A₀⁻¹ *ᵥ (v - A₁ *ᵥ w)) w ∘ e.symm

/-- Recover literal raw or zero-pivot representative coordinates at the
original specialization. The selected columns are exactly the same pivots
that were made units in the cumulative rational path domain. -/
theorem g7_rational_representative_readback
    (d : MvPolynomial (Fin m) K) (z : Fin m → K) (hd : eval z d ≠ 0)
    (A : Matrix P N (Localization.Away d)) (c : P ↪ N)
    (hp : IsUnit (A.submatrix id c).det) (v : P → Localization.Away d)
    (w : {j // j ∉ Set.range c} → Localization.Away d) (x : N → K)
    (hw : ∀ j, g7PathEval d z hd (w j) = x j.val)
    (hx : (A.map (g7PathEval d z hd)) *ᵥ x = fun i => g7PathEval d z hd (v i)) :
    (fun i => g7PathEval d z hd (g7RationalRepresentativeFill d A c v w i)) = x := by
  classical
  let f := g7PathEval d z hd
  let F := f.toRingHom
  let A₀ := A.submatrix id c
  let A₁ : Matrix P {j // j ∉ Set.range c} (Localization.Away d) :=
    A.submatrix id Subtype.val
  let rhs := v - A₁ *ᵥ w
  have hp' : IsUnit (A₀.submatrix id id).det := hp
  have he := g7_rational_prefix_lift_readback d z hd A₀ id hp' rhs
  change (fun i => F ((A₀⁻¹ *ᵥ rhs) i)) =
    ((A₀.map F)⁻¹ *ᵥ (F ∘ rhs)) at he
  have hr : F ∘ rhs = (F ∘ v) - A₁.map F *ᵥ (F ∘ w) := by
    funext i
    change F (v i - (A₁ *ᵥ w) i) = F (v i) - (A₁.map F *ᵥ (F ∘ w)) i
    rw [map_sub, RingHom.map_mulVec]
  rw [hr] at he
  have hdet : ((A.map f).submatrix id c).det ≠ 0 := by
    change (f.mapMatrix A₀).det ≠ 0
    rw [← f.map_det]
    exact isUnit_iff_ne_zero.mp (hp.map f)
  have hfill := g7_affine_pivot_fill_recovers (A.map f) c (F ∘ v) hdet x hx
  rw [← hfill]
  let e := centrePivotPartition c c.injective
  funext i
  change F (Sum.elim (A₀⁻¹ *ᵥ rhs) w (e.symm i)) =
    Sum.elim ((A₀.map F)⁻¹ *ᵥ ((F ∘ v) - A₁.map F *ᵥ fun j => x j.val))
      (fun j => x j.val) (e.symm i)
  cases e.symm i with
  | inl j =>
      change F ((A₀⁻¹ *ᵥ rhs) j) =
        (((A₀.map F)⁻¹) *ᵥ ((F ∘ v) - A₁.map F *ᵥ fun k => x k.val)) j
      have hfw : F ∘ w = fun j => x j.val := funext hw
      rw [← hfw]
      exact congrFun he j
  | inr j => exact hw j

#print axioms g7_rational_representative_readback
end RectangularH3.ThirdG9
