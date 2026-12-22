import Plateau
import Mathlib.Tactic.Linarith

namespace RectangularH3
open scoped Nat
theorem odd_four_rank_gate2159 {h m : ℕ} (hh : 2≤h) :
    expected (h*4) (2*m+1) (2*m+h*4) = (h*4)*m+3*h ↔
      (h-1)*(8*h-1)<4*m+2*h := by
  let D := 4*m+8*h-1
  let r := (h*4)*m+3*h
  let P := (h*4)*(2*m+1)*(2*m+h*4)
  have hD : 0<D := by dsimp [D]; omega
  have hr : 0<r := by dsimp [r]; omega
  have hD₁ : 1≤4*m+8*h := by omega
  have hh₁ : 1≤h := by omega
  have hh₈ : 1≤8*h := by omega
  have hh₃ : 3≤8*h := by omega
  have hD_R : D*r=P+h*(8*h-3) := by
    apply Int.ofNat_inj.mp
    simp only [D,r,P,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hD₁,Nat.cast_sub hh₃,
      Nat.cast_one,Nat.cast_ofNat]
    ring
  have hstep : D*(r-1)+(4*m+2*h)=P+(h-1)*(8*h-1) := by
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1≤r by omega),
      Nat.cast_sub hD₁,Nat.cast_sub hh₁,Nat.cast_sub hh₈,D,r,P,Nat.cast_one,Nat.cast_ofNat]
    ring
  unfold expected
  rw [show h*4+(2*m+1)+(2*m+h*4)-2=D by dsimp [D]; omega]
  change P ⌈/⌉ D = r ↔ (h-1)*(8*h-1)<4*m+2*h
  rw [ceil_eq_iff hD hr]
  omega

#print axioms odd_four_rank_gate2159
end RectangularH3
