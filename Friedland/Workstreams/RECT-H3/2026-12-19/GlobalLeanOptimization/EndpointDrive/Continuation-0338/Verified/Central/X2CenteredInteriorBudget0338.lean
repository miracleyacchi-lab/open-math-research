import Target
import X2ActualOwnerBudget0258
import Mathlib.Tactic.Linarith

namespace RectangularH3.X2
open RectangularH3.EarlyTransport46
open scoped Nat

/-- A lower margin of nine already supplies the actual two-owner floor
budget. No finite range enumeration and no abstract owner replacement. -/
theorem x2_rank_lower_margin0338 {a b c : ℕ}
    (ha : 10≤a) (hab : a≤b) (hc : L a b+9≤c) :
    a*(b+2)≤2*expected a b c := by
  let D:=L a b+c
  have hL : L a b+2=a+b := by unfold L; omega
  have hd : 0<D := by dsimp[D]; omega
  have hDen : a+b+c-2=D := by dsimp[D]; omega
  have hM : 9*(b-2)≥4*L a b := by omega
  have hT : (c-L a b)*(b-2)≥4*L a b := le_trans hM
    (Nat.mul_le_mul_right _ (by omega))
  have hcs : c-L a b+L a b=c := by omega
  have hbs : b-2+2=b := by omega
  have hCore : (b+2)*D≤2*b*c := by
    have hA : (c-L a b)*b=(c-L a b)*(b-2)+2*(c-L a b) := by
      rw [Nat.mul_comm 2 (c-L a b),←Nat.mul_add,hbs]
    have hB : c*b=(c-L a b)*b+L a b*b := by
      rw [←Nat.add_mul,hcs]
    dsimp[D]
    nlinarith
  have hr : a*b*c≤D*expected a b c := by
    change a*b*c≤D*(a*b*c ⌈/⌉ (a+b+c-2))
    rw [hDen]
    exact (_root_.ceilDiv_le_iff_le_mul hd).mp le_rfl
  have h1 : a*(b+2)*D≤2*a*b*c := by
    calc
      _ = a*((b+2)*D) := by ring
      _ ≤ a*(2*b*c) := Nat.mul_le_mul_left a hCore
      _ = 2*a*b*c := by ring
  have h2 : 2*a*b*c≤(2*expected a b c)*D := by nlinarith
  exact (Nat.mul_le_mul_right_iff hd).mp (h1.trans h2)

/-- A twelve-unit upper margin supplies the strict common out-plane
budget, using the exact ceiling of the original rank. -/
theorem x2_rank_upper_margin0338 {a b c : ℕ}
    (ha : 10≤a) (hab : a≤b) (hc : c+12≤2*L a b) :
    (2*expected a b c)/a+(expected a b c)/a+2<2*b := by
  let D:=L a b+c
  let R:=expected a b c
  have hL : L a b+2=a+b := by unfold L; omega
  have hd : 0<D := by dsimp[D]; omega
  have hDen : a+b+c-2=D := by dsimp[D]; omega
  have hX : (2*a+3)*(3*L a b-12)<12*a*b := by
    have h1 : 3*L a b-12+18=3*(a+b) := by omega
    have h2 : (6*a-9)*a≤(6*a-9)*b := Nat.mul_le_mul_left _ hab
    have h3 : 6*a-9+9=6*a := by omega
    have h4 : (6*a-9)*a+9*a=6*a*a := by rw [←Nat.add_mul,h3]
    have h5 : (6*a-9)*b+9*b=6*a*b := by rw [←Nat.add_mul,h3]
    have h6 : (2*a+3)*(3*L a b-12)+(2*a+3)*18=(2*a+3)*(3*(a+b)) := by
      rw [←Nat.mul_add,h1]
    nlinarith
  have hY : (2*a+3)*D< a*b*(2*L a b-c) := by
    have hDle : D≤3*L a b-12 := by dsimp[D]; omega
    have hS : 12≤2*L a b-c := by omega
    calc
      _ ≤ (2*a+3)*(3*L a b-12) := Nat.mul_le_mul_left _ hDle
      _ < 12*a*b := hX
      _ ≤ a*b*(2*L a b-c) := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (a*b) hS
  have hceil : R*D<a*b*c+D := by
    have hR : R=a*b*c ⌈/⌉ D := by dsimp[R,expected]; rw [hDen]
    have hc0 (s : Nat) : R≤s ↔ a*b*c≤D*s := by
      rw [hR]
      exact _root_.ceilDiv_le_iff_le_mul hd
    by_cases h0 : R=0
    · rw [h0,zero_mul]; omega
    have hp : D*(R-1)<a*b*c := by
      apply Nat.lt_of_not_ge
      intro h
      have := (hc0 (R-1)).mpr h
      omega
    have hE : D*(R-1)+D=D*R := by rw [←Nat.mul_succ]; congr 1; omega
    rw [Nat.mul_comm R D]
    omega
  have hS : 2*L a b-c+c=2*L a b := by omega
  have hZ : (3*R+2*a)*D<2*a*b*D := by
    have hEq : a*b*(2*L a b-c)+a*b*c=2*a*b*L a b := by
      rw [←Nat.mul_add,hS]
      ring
    dsimp[D] at *
    nlinarith
  have hR : 3*R+2*a<2*a*b := (Nat.mul_lt_mul_right hd).mp hZ
  have hQ₁ : ((2*R)/a)*a≤2*R := Nat.div_mul_le_self _ _
  have hQ₂ : (R/a)*a≤R := Nat.div_mul_le_self _ _
  have hQ : (((2*R)/a+R/a+2)*a) < (2*b)*a := by nlinarith
  exact (Nat.mul_lt_mul_right (by omega : 0<a)).mp hQ

theorem x2_centered_interior_owner_budget0338 {a b c : ℕ}
    (ha : 10≤a) (hab : a≤b) (hl : L a b+9≤c) (hu : c+12≤2*L a b)
    (G : Equiv.Perm (Fin a)) :
    let M:=balancedOwner100 a (expected a b c)
    let d:=fun u=>M u+M (finRotate a u)-b
    (∀u,2≤d u) ∧ (∀u,d u<b-M ((G.trans (finRotate a)) u)) := by
  intro M d
  have hD := x2_rank_lower_margin0338 ha hab hl
  have hU := x2_rank_upper_margin0338 ha hab hu
  have h := x2_actual_owner_budget0258 (by omega : 0<a) G (R:=expected a b c) hD
  exact ⟨h.1,h.2.2 hU⟩

#print axioms x2_rank_lower_margin0338
#print axioms x2_rank_upper_margin0338
#print axioms x2_centered_interior_owner_budget0338
end RectangularH3.X2
