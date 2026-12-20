import SharedSpineSamePolynomialContact
import Mathlib.Data.Matrix.Mul

namespace RectangularH3.SharedSpine.Literal
open Polynomial Matrix
open scoped BigOperators

abbrev RawArm (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

/-- Transpose of the three literal arms in ProjectedTangent.lean,
over the original polynomially moving roster. No rank compression here. -/
noncomputable def actualNormalRows {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ[X]) (y : Fin r → Fin b → ℂ[X])
    (z : Fin r → Fin c → ℂ[X]) :
    Matrix (RawArm a b c r) (RawIndex a b c) ℂ[X] :=
  fun (s,o) (i,j,k) =>
    match o with
    | .inl h => if h = i then y s j*z s k else 0
    | .inr (.inl h) => if h = j then x s i*z s k else 0
    | .inr (.inr h) => if h = k then x s i*y s j else 0

noncomputable def literalArmCoeffs {a b c r : ℕ}
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ) : RawArm a b c r → ℂ[X] :=
  fun (t,o) => match o with
    | .inl i => Polynomial.C (ρ t |>.1 i)
    | .inr (.inl j) => Polynomial.C (ρ t |>.2 j)
    | .inr (.inr k) => Polynomial.C (w t k)

noncomputable def literalPolyLiftTerm {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ[X]) (y : Fin r → Fin b → ℂ[X])
    (z : Fin r → Fin c → ℂ[X]) (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ)
    (s : Fin r) (I : RawIndex a b c) :
    ℂ[X] :=
  let (i,j,k) := I
  (Polynomial.C ((ρ s).1 i)*y s j + x s i*Polynomial.C ((ρ s).2 j))*z s k +
  x s i*y s j*Polynomial.C (w s k)

theorem actualNormalRows_transpose_apply {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ[X]) (y : Fin r → Fin b → ℂ[X])
    (z : Fin r → Fin c → ℂ[X]) (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ)
    (i : Fin a) (j : Fin b) (k : Fin c) :
    ((actualNormalRows x y z)ᵀ *ᵥ literalArmCoeffs ρ w) (i,j,k) =
      ∑ s, literalPolyLiftTerm x y z ρ w s (i,j,k) := by
  classical
  change (∑ q : RawArm a b c r, actualNormalRows x y z q (i,j,k)*literalArmCoeffs ρ w q) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [actualNormalRows, literalArmCoeffs, literalPolyLiftTerm, ite_mul, Finset.sum_ite_eq']
  ring

/-- Same normal equations, same arbitrary fixed lift coefficients. -/
theorem normalPairing_of_actual_normal_rows {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ[X]) (y : Fin r → Fin b → ℂ[X])
    (z : Fin r → Fin c → ℂ[X]) (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ)
    (N : RawIndex a b c → ℂ[X])
    (hN : actualNormalRows x y z *ᵥ N = 0) :
    normalPairing N (fun I => ∑ s, literalPolyLiftTerm x y z ρ w s I) = 0 := by
  have hM : (fun I : RawIndex a b c => ∑ s, literalPolyLiftTerm x y z ρ w s I) =
      (actualNormalRows x y z)ᵀ *ᵥ literalArmCoeffs ρ w := by
    funext I
    rcases I with ⟨i,j,k⟩
    exact (actualNormalRows_transpose_apply x y z ρ w i j k).symm
  rw [hM]
  change N ⬝ᵥ ((actualNormalRows x y z)ᵀ *ᵥ literalArmCoeffs ρ w) = 0
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hN, zero_dotProduct]

/-- One original label moves, with all other labels retained verbatim. -/
noncomputable def oneLabelPencil {r d : ℕ} (x : Fin r → Fin d → ℂ)
    (s : Fin r) (η : Fin d → ℂ) : Fin r → Fin d → ℂ[X] :=
  fun t i => if t=s then pencilValue (x t i) (η i) else Polynomial.C (x t i)

noncomputable def otherRawLift {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ) (s : Fin r)
    (I : RawIndex a b c) : ℂ :=
  ∑ t ∈ Finset.univ.erase s,
    (pairD (x t) (ρ t).1 (y t) (ρ t).2 I.1 I.2.1 * z t I.2.2 +
      radial (x t) (y t) I.1 I.2.1 * w t I.2.2)

/-- The one-marked polynomial normal input in hkill is supplied by the
kernel of the moved original three-arm rows. The unmodified labels are
not an arbitrary additional polynomial term. -/
theorem normalPairing_of_one_label_actual_rows {a b c r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (w : Fin r → Fin c → ℂ)
    (s : Fin r) (η : Vel a b) (ζ : Fin c → ℂ)
    (N : RawIndex a b c → ℂ[X])
    (hN : actualNormalRows (oneLabelPencil x s η.1) (oneLabelPencil y s η.2)
      (oneLabelPencil z s ζ) *ᵥ N = 0) :
    normalPairing N (oneMarkedLiftPolynomial (otherRawLift x y z ρ w s)
      (x s) (y s) (z s) (w s) (ρ s) η ζ) = 0 := by
  have H := normalPairing_of_actual_normal_rows _ _ _ ρ w N hN
  have hsum : (fun I => ∑ t, literalPolyLiftTerm (oneLabelPencil x s η.1)
      (oneLabelPencil y s η.2) (oneLabelPencil z s ζ) ρ w t I) =
      oneMarkedLiftPolynomial (otherRawLift x y z ρ w s) (x s) (y s) (z s) (w s) (ρ s) η ζ := by
    funext I
    rcases I with ⟨i,j,k⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    dsimp only [oneMarkedLiftPolynomial, otherRawLift]
    rw [map_sum Polynomial.C]
    have hother : ∑ t ∈ Finset.univ.erase s,
        literalPolyLiftTerm (oneLabelPencil x s η.1) (oneLabelPencil y s η.2)
          (oneLabelPencil z s ζ) ρ w t (i,j,k) =
        ∑ t ∈ Finset.univ.erase s, Polynomial.C
          (pairD (x t) (ρ t).1 (y t) (ρ t).2 i j * z t k +
            radial (x t) (y t) i j * w t k) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hts := (Finset.mem_erase.mp ht).1
      simp [literalPolyLiftTerm, oneLabelPencil, hts, pairD, radial]
    rw [hother]
    simp [literalPolyLiftTerm,oneLabelPencil]
    ring
  rw [hsum] at H
  exact H

#print axioms normalPairing_of_one_label_actual_rows
end RectangularH3.SharedSpine.Literal
