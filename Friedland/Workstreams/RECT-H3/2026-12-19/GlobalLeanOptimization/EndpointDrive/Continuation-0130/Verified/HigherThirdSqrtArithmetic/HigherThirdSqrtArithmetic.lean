import CorrectedNormalized
import Mathlib.Data.Nat.Sqrt

namespace RectangularH3.LowDeficit

def higherSqrtK (b : ℕ) := Nat.sqrt (4*b-1)+1

theorem higher_sqrt_k_exact (b : ℕ) (hb : 0<b) :
    (higherSqrtK b-1)^2 < 4*b ∧ 4*b ≤ (higherSqrtK b)^2 := by
  unfold higherSqrtK
  have h1 := Nat.sqrt_le' (4*b-1)
  have h2 := Nat.lt_succ_sqrt' (4*b-1)
  rw [Nat.succ_eq_add_one] at h2
  simp only [Nat.add_sub_cancel]
  omega

/-- The exact §4 sqrt reserve parameters with t=0. It applies already
from b=203, without rerouting a row to a different geometric condition. -/
theorem higher_third_sqrt_reserve (a b E : ℕ)
    (hb : 203≤b) (hab : a≤b) (hE : 2*b<E)
    (hQ : 4*E<5*(a+b-2)) :
    let k := higherSqrtK b
    let B := b-k
    let h := (E+B-1)/B
    let p := max k (h+(h-1)*(k-h))
    let T := B/h
    h=3 ∧ p=2*k-3 ∧ p<a ∧ k≤T ∧ (a-1)*k≤(a-p)*T := by
  dsimp only
  set k := higherSqrtK b
  have hkexact := higher_sqrt_k_exact b (by omega)
  set m := b/7 with hm
  have hml : 29≤m := by omega
  have hn : 0 ≤ (m-29)*(m+1) := Nat.zero_le _
  rw [Nat.sub_mul, show 29*(m+1) = 29*m+29 by ring] at hn
  have hm2 : m*m ≥ 28*m+29 := by
    have H := Nat.mul_le_mul_right (m+1) hml
    simp only [Nat.mul_add] at H
    omega
  have hkm : k≤m := by
    unfold higherSqrtK at *
    have H : 4*b-1<m*m := by omega
    exact (Nat.sqrt_lt.mpr H)
  have hk : 7*k≤b := by omega
  have hkmin : 3≤k := by nlinarith [hkexact.2]
  set B := b-k with hB
  have hB0 : 0<B := by omega
  have hceil : (E+B-1)/B = 3 := by
    have hlow := (Nat.le_div_iff_mul_le hB0).mpr (by omega : 3*B≤E+B-1)
    have hhigh := (Nat.div_lt_iff_lt_mul hB0).mpr (by omega : E+B-1<4*B)
    omega
  rw [hceil]
  have hp : max k (3+(3-1)*(k-3))=2*k-3 := by omega
  rw [hp]
  set T := B/3 with hT
  have hT25 : 7*b ≤ 25*T := by omega
  have hkap : 11*a ≤ 21*(a-(2*k-3)) := by omega
  have hmul : 77*(a*b) ≤ 525*((a-(2*k-3))*T) := calc
    _ = (11*a)*(7*b) := by ring
    _ ≤ (21*(a-(2*k-3)))*(25*T) := Nat.mul_le_mul hkap hT25
    _ = _ := by ring
  have hmul' : 7*(a*k) ≤ a*b := by simpa [Nat.mul_left_comm] using Nat.mul_le_mul_left a hk
  have hcap : a*k≤(a-(2*k-3))*T := by omega
  exact ⟨rfl,rfl,by omega,by omega,(Nat.mul_le_mul_right k (Nat.sub_le a 1)).trans hcap⟩

#print axioms higher_sqrt_k_exact
#print axioms higher_third_sqrt_reserve
end RectangularH3.LowDeficit
