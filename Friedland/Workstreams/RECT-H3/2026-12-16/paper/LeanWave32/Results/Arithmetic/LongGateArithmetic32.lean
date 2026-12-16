import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.AC.Main
import Lean.Elab.Tactic.RCases

namespace RectangularH3.LongGateArithmetic32

/-- A division-free test for the exact remainder obstruction in the quotient cap. -/
theorem quotient_iff {N r c L : Nat} (hc : 0<c) :
    3*N≤3*r+(3*r/c)*L ↔
      3*(N*c)+(3*r%c)*L≤3*(r*(c+L)) := by
  let q := 3*r/c
  let s := 3*r%c
  have hd : s+c*q=3*r := Nat.mod_add_div _ _
  have h : c*q*L+s*L=(3*r)*L := by
    rw [←Nat.add_mul, Nat.add_comm, hd]
  have h₁ : (3*N)*c = 3*(N*c) := Nat.mul_assoc ..
  have h₂ : (3*r+q*L)*c+s*L=3*(r*(c+L)) := by
    calc
      _ = (3*r)*c+(c*q*L+s*L) := by rw [Nat.add_mul]; ac_rfl
      _ = (3*r)*c+(3*r)*L := by rw [h]
      _ = 3*(r*(c+L)) := by rw [Nat.mul_add r c L, Nat.mul_add 3 (r*c) (r*L), Nat.mul_assoc 3 r c, Nat.mul_assoc 3 r L]
  constructor
  · intro H
    change 3*N≤3*r+q*L at H
    have H' := Nat.mul_le_mul_right c H
    change 3*(N*c)+s*L≤3*(r*(c+L))
    omega
  · intro H
    change 3*(N*c)+s*L≤3*(r*(c+L)) at H
    apply Nat.le_of_not_gt
    intro hn
    have bad : (3*r+q*L)*c < (3*N)*c :=
      Nat.mul_lt_mul_of_pos_right (by exact hn) hc
    omega

/-- In the strict domain, the floor cap's lower bound is automatic. -/
theorem three_le_floor {N r c L : Nat} (hc : 0<c)
    (hsize : c+L≤N) (hceil : N*c≤r*(c+L)) :
    3≤3*r/c := by
  have ht : c*(c+L)≤r*(c+L) :=
    Nat.le_trans (show c*(c+L)≤N*c from by rw [Nat.mul_comm N c]; exact Nat.mul_le_mul_left c hsize) hceil
  have hrc : c≤r := by
    apply Nat.le_of_not_gt
    intro h
    have h' := Nat.mul_lt_mul_of_pos_right (show r<c by omega) (show 0<c+L by omega)
    omega
  exact (Nat.le_div_iff_mul_le hc).2 (by rw [Nat.mul_comm]; omega)

/-- Exact two-obstruction factorization, including the transition where either cap binds. -/
theorem gate_iff {a N r c L : Nat} (ha : 3≤a) (hc : 0<c)
    (hsize : c+L≤N) (hceil : N*c≤r*(c+L)) :
    (3≤min a (3*r/c) ∧ 3*N≤3*r+min a (3*r/c)*L) ↔
      3*N≤3*r+a*L ∧ 3*(N*c)+(3*r%c)*L≤3*(r*(c+L)) := by
  have hq := three_le_floor hc hsize hceil
  have hx := quotient_iff (N:=N) (r:=r) (L:=L) hc
  constructor
  · rintro ⟨_,h⟩
    exact ⟨Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.min_le_left ..)) _),
      hx.1 (Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.min_le_right ..)) _))⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨(by omega),?_⟩
    by_cases h : a≤3*r/c
    · rwa [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega)]
      exact hx.2 h₂

/-- The first-axis cap is automatic if the third-axis denominator is at least 3b. -/
theorem cap_free {a b r c L : Nat} (hc : 0<c)
    (hwide : 3*b≤c+L) (hceil : (a*b)*c≤r*(c+L)) :
    3*(a*b)≤3*r+a*L := by
  have h₁ : 3*(a*b)≤a*(c+L) := by
    calc
      _ = a*(3*b) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left a hwide
  have h₂ : (3*(a*b))*c≤(3*r)*(c+L) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hceil
  have H₁ := Nat.mul_le_mul_right L h₁
  have H₂ := Nat.add_le_add h₂ H₁
  have e₁ : (3*(a*b))*c+(3*(a*b))*L = (3*(a*b))*(c+L) := by rw [Nat.mul_add]
  have e₂ : (3*r)*(c+L)+(a*(c+L))*L = (3*r+a*L)*(c+L) := by rw [Nat.add_mul]; ac_rfl
  rw [e₁,e₂] at H₂
  apply Nat.le_of_not_gt
  intro h
  have H₃ := Nat.mul_lt_mul_of_pos_right
    (show 3*r+a*L < 3*(a*b) by omega) (show 0<c+L by omega)
  omega

#print axioms quotient_iff
#print axioms three_le_floor
#print axioms gate_iff
#print axioms cap_free

end RectangularH3.LongGateArithmetic32
