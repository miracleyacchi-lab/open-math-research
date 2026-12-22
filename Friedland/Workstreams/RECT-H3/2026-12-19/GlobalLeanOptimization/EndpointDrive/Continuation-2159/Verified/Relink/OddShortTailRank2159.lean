import Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace RectangularH3
open scoped Nat

theorem expected_odd_short_tail_2159 {h e m : ℕ} (hh : 2≤h) (he₀ : 1≤e) (he₁ : e≤3) :
    expected (h*4+e) (2*m+1) (2*m+(h*4+e)) = (h*4+e)*m+(3*h+e) ↔
    (h*4+e)*(2*(h*4+e)-3)<(4-e)*(4*m+2*(h*4+e)-1) := by
  let a := h*4+e
  let N := a*(2*m+1)*(2*m+a)
  let D := 4*m+2*a-1
  let R := a*m+(3*h+e)
  have ha : 9≤a := by dsimp [a]; omega
  have hd : 0<D := by dsimp [D]; omega
  have hr : 0<R := by dsimp [R]; omega
  have hD : a+(2*m+1)+(2*m+a)-2=D := by dsimp [D]; omega
  change expected a (2*m+1) (2*m+a)=R ↔ a*(2*a-3)<(4-e)*D
  unfold expected
  rw [hD,ceil_eq_iff hd hr]
  change (D*(R-1)<N ∧ N≤D*R) ↔ a*(2*a-3)<(4-e)*D
  have hzD : (D:ℤ)=4*(m:ℤ)+2*(a:ℤ)-1 := by
    dsimp [D]
    push_cast [Nat.cast_sub (show 1≤4*m+2*a by omega)]
    rfl
  have hzR : (R:ℤ)=(a:ℤ)*(m:ℤ)+(3*(h:ℤ)+(e:ℤ)) := by dsimp [R]
  have hzN : (N:ℤ)=(a:ℤ)*(2*(m:ℤ)+1)*(2*(m:ℤ)+(a:ℤ)) := by dsimp [N]
  have hza : (a:ℤ)=(h:ℤ)*4+e := by dsimp [a]
  have upE : 4*((D:ℤ)*(R:ℤ)-(N:ℤ))=(a:ℤ)*(2*(a:ℤ)-3)+(e:ℤ)*(D:ℤ) := by
    rw [hzD,hzR,hzN,hza]
    ring
  have lowE : 4*((N:ℤ)-(D:ℤ)*((R:ℤ)-1))=(4-(e:ℤ))*(D:ℤ)-(a:ℤ)*(2*(a:ℤ)-3) := by nlinarith only [upE]
  have hp : 0≤(a:ℤ)*(2*(a:ℤ)-3) := mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hq : 0≤(e:ℤ)*(D:ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hUp : N≤D*R := by
    have hz : (N:ℤ)≤(D:ℤ)*(R:ℤ) := by nlinarith only [upE,hp,hq]
    exact_mod_cast hz
  have lhs : (D*(R-1)<N) ↔ (D:ℤ)*((R:ℤ)-1)<(N:ℤ) := by
    rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_sub (show 1≤R by omega), Nat.cast_one]
  have rhs : (a*(2*a-3)<(4-e)*D) ↔ (a:ℤ)*(2*(a:ℤ)-3)<(4-(e:ℤ))*(D:ℤ) := by
    rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_sub (show 3≤2*a by omega),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show e≤4 by omega)]
    norm_num
  rw [lhs,rhs]
  exact ⟨fun h₀ => by nlinarith only [h₀.1,lowE],fun h₀ => ⟨by nlinarith only [h₀,lowE],hUp⟩⟩
#print axioms expected_odd_short_tail_2159
end RectangularH3
