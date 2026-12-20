import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace RectangularH3.ThirdNegativeArithmetic

/-- Inside a fixed quotient slab, the matching residual is a pair of
linear inequalities in the width, using Nat inequalities without
subtraction at the endpoints. For gap three use k = 2*a-1. -/
theorem residual_quotient_interval {a b q k : Nat} (hk : 0<k) (ha : 2*q≤a) :
    let D := k+2*b
    let r := (a*b)%D
    ((a*b)/D=q ∧ 3≤r ∧ r+2≤D) ↔
      q*k+3≤(a-2*q)*b ∧ (a-2*q)*b+2≤(q+1)*k+2*b := by
  let D := k+2*b
  let r := (a*b)%D
  have hD : 0<D := by dsimp [D]; omega
  have hs : (a-2*q)*b+(2*q)*b=a*b := by rw [←Nat.add_mul,Nat.sub_add_cancel ha]
  have hq : D*q=q*k+(2*q)*b := by dsimp [D]; ring
  change ((a*b)/D=q ∧ 3≤r ∧ r+2≤D) ↔ _
  constructor
  · rintro ⟨hdiv, hlow, hupp⟩
    have hsum : r+D*q=a*b := by
      have t := Nat.mod_add_div (a*b) D
      rw [hdiv] at t
      exact t
    have hh : (a-2*q)*b=q*k+r := by omega
    rw [hh]
    dsimp [D] at hupp
    rw [Nat.add_mul]
    omega
  · rintro ⟨hlow,hupp⟩
    have hm : D*q ≤ a*b := by omega
    have hnext : D*(q+1)=(q+1)*k+(2*q)*b+2*b := by dsimp [D]; ring
    have hlt : a*b<D*(q+1) := by omega
    have hdiv : (a*b)/D=q := by
      have h₁ : q ≤ (a*b)/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hm)
      have h₂ : (a*b)/D < q+1 := (Nat.div_lt_iff_lt_mul hD).mpr (by simpa [Nat.mul_comm] using hlt)
      omega
    have hsum : r+D*q=a*b := by
      have t := Nat.mod_add_div (a*b) D
      rw [hdiv] at t
      exact t
    have hh : (a-2*q)*b=q*k+r := by omega
    refine ⟨hdiv,by omega,?_⟩
    dsimp [D]
    rw [Nat.add_mul] at hupp
    omega

#print axioms residual_quotient_interval
end RectangularH3.ThirdNegativeArithmetic
