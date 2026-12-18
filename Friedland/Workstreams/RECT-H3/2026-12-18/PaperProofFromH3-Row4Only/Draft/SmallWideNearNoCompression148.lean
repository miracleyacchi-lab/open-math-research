import LowDeficitProjection127
import Mathlib.Tactic.Ring

/-! The lower #4 formats already have distinct endpoint ranks. This
rules out applying the plateau optimization to the expensive NEAR12 band. -/
namespace RectangularH3.SmallWide
open scoped Nat

theorem lowerNear_rank_steps148 {a b c : ℕ}
    (ha : 13≤a) (ha' : a≤24) (hb : 65≤b)
    (hs : Strict a b c) (hnear : c+6≤2*L a b) :
    expected a b c < expected a b (c+1) := by
  let A := a*b
  let D := L a b+c
  let r := expected a b c
  let s := expected a b (c+1)
  have hD : 0<D := by dsimp [D, L]; omega
  have hD' : 0<D+1 := by omega
  have heq : a+b+c-2=D := by dsimp [D,L]; omega
  have heq' : a+b+(c+1)-2=D+1 := by dsimp [D,L]; omega
  have hr : r=A*c ⌈/⌉ D := by change expected a b c = _; rw [expected,heq]
  have hs' : s=A*(c+1) ⌈/⌉ (D+1) := by change expected a b (c+1) = _; rw [expected,heq']
  have hr0 : 0<r := LowDeficit127.expected_pos hs
  have h₁ : (r-1)*D<A*c := by
    by_contra! hn
    have hh : A*c ⌈/⌉ D≤r-1 := (_root_.ceilDiv_le_iff_le_mul hD).mpr
      (by simpa only [Nat.mul_comm] using hn)
    rw [←hr] at hh
    omega
  have h₂ : A*(c+1)≤(D+1)*s := (_root_.ceilDiv_le_iff_le_mul hD').mp hs'.symm.le
  have h₃ : r*D<A*c+D := by
    have he : (r-1)*D+D=r*D := by
      calc
        _ = (r-1+1)*D := by rw [Nat.add_mul,one_mul]
        _ = _ := by rw [Nat.sub_add_cancel hr0]
    omega
  have hd : D+1≤3*L a b := by dsimp [D]; omega
  have hA : 9*L a b≤A := by
    have h := Nat.mul_le_mul_right b ha
    dsimp [A,L]
    omega
  have hMass : D*(D+1)≤A*L a b := by
    calc
      D*(D+1) ≤ (3*L a b)*(3*L a b) := Nat.mul_le_mul (by omega) hd
      _ = (9*L a b)*L a b := by ring
      _ ≤ A*L a b := Nat.mul_le_mul_right _ hA
  by_contra! hnot
  have hsr : A*(c+1)≤(D+1)*r := h₂.trans (Nat.mul_le_mul_left _ hnot)
  have hlo : A*(c+1)*D≤(r*D)*(D+1) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right D hsr
  have hhi := Nat.mul_lt_mul_of_pos_right h₃ hD'
  have he : (A*c+D)*(D+1)+A*L a b = A*(c+1)*D+D*(D+1) := by dsimp only [D]; ring
  omega

#print axioms lowerNear_rank_steps148
end RectangularH3.SmallWide
