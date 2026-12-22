import Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3
open scoped Nat

theorem expected_below_q_symbolic_2159 {h m : ℕ} (hh : 2≤h) (hm : 2*h+1≤m)
    (hu : m≤2*h*h+2*h) :
    expected (4*h+1) (2*m) (2*m+4*h)= (4*h+1)*m+h ↔
      (h-1)*(8*h-1)<5*m := by
  let N : ℕ := (4*h+1)*(2*m)*(2*m+4*h)
  let D : ℕ := 4*m+8*h-1
  let R : ℕ := (4*h+1)*m+h
  have hd : 0<D := by dsimp [D]; omega
  have hr : 0<R := by dsimp [R]; omega
  have hD : 4*h+1+2*m+(2*m+4*h)-2=D := by dsimp [D]; omega
  unfold expected
  rw [hD,ceil_eq_iff hd hr]
  change (D*(R-1)<N ∧ N≤D*R) ↔ _
  have hzD : (D:ℤ)=4*(m:ℤ)+8*(h:ℤ)-1 := by
    dsimp [D]
    push_cast [Nat.cast_sub (show 1≤4*m+8*h by omega)]
    rfl
  have hzR : (R:ℤ)=(4*(h:ℤ)+1)*(m:ℤ)+(h:ℤ) := by dsimp [R]
  have hzN : (N:ℤ)=(4*(h:ℤ)+1)*(2*(m:ℤ))*(2*(m:ℤ)+4*(h:ℤ)) := by dsimp [N]
  have upE : (D:ℤ)*(R:ℤ)-(N:ℤ)=8*(h:ℤ)*(h:ℤ)-(h:ℤ)-(m:ℤ) := by rw [hzD,hzR,hzN]; ring
  have lowE : (N:ℤ)-(D:ℤ)*((R:ℤ)-1)=5*(m:ℤ)-((h:ℤ)-1)*(8*(h:ℤ)-1) := by rw [hzD,hzR,hzN]; ring
  have huZ : (m:ℤ)≤2*(h:ℤ)*(h:ℤ)+2*(h:ℤ) := by exact_mod_cast hu
  have hp : 0≤(h:ℤ)*(2*(h:ℤ)-1) := mul_nonneg (by positivity) (by omega)
  have hUp : N≤D*R := by
    have hz : (N:ℤ)≤(D:ℤ)*(R:ℤ) := by nlinarith only [upE,huZ,hp]
    exact_mod_cast hz
  have lhs : (D*(R-1)<N) ↔ (D:ℤ)*((R:ℤ)-1)<(N:ℤ) := by
    rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_sub (show 1≤R by omega), Nat.cast_one]
  have rhs : ((h-1)*(8*h-1)<5*m) ↔ ((h:ℤ)-1)*(8*(h:ℤ)-1)<5*(m:ℤ) := by
    rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_sub (show 1≤h by omega),
      Nat.cast_sub (show 1≤8*h by omega), Nat.cast_mul, Nat.cast_mul]
    norm_num
  rw [lhs,rhs]
  exact ⟨fun h₀ => by linarith only [h₀.1,lowE],fun h₀ => ⟨by linarith only [h₀,lowE],hUp⟩⟩
#print axioms expected_below_q_symbolic_2159
end RectangularH3
