import SharedSpineLiftContactDifferential
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.NatAntidiagonal

namespace RectangularH3.SharedSpine.Literal
open Polynomial
open scoped BigOperators

abbrev RawIndex (a b c : ℕ) := Fin a × Fin b × Fin c

noncomputable def pencilValue (x dx : ℂ) : ℂ[X] := Polynomial.C x + Polynomial.C dx * X

theorem coeff_one_mul_complex (P Q : ℂ[X]) :
    (P*Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
  rw [h]
  simp

theorem coeff_zero_mul_complex (P Q : ℂ[X]) :
    (P*Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp

/-- A fixed lift under one actual marked linear motion. Other labels are
constant; the first chart coordinates are the original x,y,z. -/
noncomputable def oneMarkedLiftPolynomial {a b c : ℕ}
    (other : RawIndex a b c → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z w : Fin c → ℂ)
    (ρ η : Vel a b) (ζ : Fin c → ℂ) :
    RawIndex a b c → ℂ[X] := fun (i,j,k) =>
  let xT := pencilValue (x i) (η.1 i)
  let yT := pencilValue (y j) (η.2 j)
  let zT := pencilValue (z k) (ζ k)
  Polynomial.C (other (i,j,k)) +
    (Polynomial.C (ρ.1 i)*yT+xT*Polynomial.C (ρ.2 j))*zT +
    xT*yT*Polynomial.C (w k)

theorem oneMarkedLiftPolynomial_coeff_one {a b c : ℕ}
    (other : RawIndex a b c → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z w : Fin c → ℂ)
    (ρ η : Vel a b) (ζ : Fin c → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
    (oneMarkedLiftPolynomial other x y z w ρ η ζ (i,j,k)).coeff 1 =
      pairD x ρ.1 y ρ.2 i j * ζ k +
      pairD ρ.1 η.1 ρ.2 η.2 i j * z k +
      pairD x η.1 y η.2 i j * w k := by
  simp [oneMarkedLiftPolynomial, pencilValue, coeff_one_mul_complex, pairD]
  ring

noncomputable def normalPairing {I : Type*} [Fintype I] (N M : I → ℂ[X]) : ℂ[X] :=
  ∑ j, N j * M j

/-- Genuine degree-one differentiated normal pairing along a polynomial
kernel section. The second hypothesis is the rank-tangent vanishing of
the moving normal on the original pure lift (the same M(0)). -/
theorem differentiated_normal_kill {I : Type*} [Fintype I]
    (N M : I → ℂ[X]) (hvanish : normalPairing N M = 0)
    (hfixed : ∑ j, (N j).coeff 1 * (M j).coeff 0 = 0) :
    ∑ j, (N j).coeff 0 * (M j).coeff 1 = 0 := by
  have H := congrArg (fun p : ℂ[X] => p.coeff 1) hvanish
  simp only [normalPairing, finsetSum_coeff, coeff_one_mul_complex, Finset.sum_add_distrib,
    coeff_zero, hfixed, add_zero] at H
  exact H

/-- Direct output for one literal contact variation, with no implicit
change of marks or pair coordinates. -/
theorem oneMarked_original_normal_kill {a b c : ℕ}
    (other : RawIndex a b c → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z w : Fin c → ℂ)
    (ρ η : Vel a b) (ζ : Fin c → ℂ)
    (N : RawIndex a b c → ℂ[X])
    (hvanish : normalPairing N (oneMarkedLiftPolynomial other x y z w ρ η ζ) = 0)
    (hfixed : ∑ i, (N i).coeff 1 *
      (oneMarkedLiftPolynomial other x y z w ρ η ζ i).coeff 0 = 0) :
    ∑ i : RawIndex a b c, (N i).coeff 0 *
      (pairD x ρ.1 y ρ.2 i.1 i.2.1 * ζ i.2.2 +
        pairD ρ.1 η.1 ρ.2 η.2 i.1 i.2.1 * z i.2.2 +
        pairD x η.1 y η.2 i.1 i.2.1 * w i.2.2) = 0 := by
  have h := differentiated_normal_kill N _ hvanish hfixed
  trans (∑ i : RawIndex a b c, (N i).coeff 0 *
    (oneMarkedLiftPolynomial other x y z w ρ η ζ i).coeff 1)
  · apply Finset.sum_congr rfl
    rintro ⟨i,j,k⟩ _
    rw [oneMarkedLiftPolynomial_coeff_one]
  · exact h

#print axioms oneMarked_original_normal_kill
end RectangularH3.SharedSpine.Literal
