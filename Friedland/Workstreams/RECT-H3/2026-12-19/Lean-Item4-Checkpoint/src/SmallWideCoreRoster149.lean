import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The exact two-type multiplicities used in CORE_FANS §1 and MARKED_ATLAS.
No width cutoff and no search over the number of copies. -/
namespace RectangularH3.FortyEight.SmallWide

theorem coreUnimodularRoster149 (l r u v B H : ℤ)
    (hdet : l*v-u*r=1) (hlo : u*H≤v*B) (hhi : r*B≤l*H) :
    ∃ (m n : ℕ), (m:ℤ)=v*B-u*H ∧ (n:ℤ)=l*H-r*B ∧
      (m:ℤ)*l+(n:ℤ)*u=B ∧ (m:ℤ)*r+(n:ℤ)*v=H := by
  let a := v*B-u*H
  let b := l*H-r*B
  have ha : 0≤a := sub_nonneg.mpr hlo
  have hb : 0≤b := sub_nonneg.mpr hhi
  refine ⟨a.toNat,b.toNat,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,?_,?_⟩ <;>
    rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb]
  · change (v*B-u*H)*l+(l*H-r*B)*u = B
    calc
      _ = (l*v-u*r)*B := by ring
      _ = B := by rw [hdet,one_mul]
  · change (v*B-u*H)*r+(l*H-r*B)*v = H
    calc
      _ = (l*v-u*r)*H := by ring
      _ = H := by rw [hdet,one_mul]

theorem coreRadialCount149 (p l r u v B H : ℕ)
    (h₁ : r≤p*l) (h₂ : v≤p*u) (hH : H≤p*B)
    (m n : ℕ) (hw : m*l+n*u=B) (hd : m*r+n*v=H) :
    m*(p*l-r)+n*(p*u-v)=p*B-H := by
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
  have hmr := Nat.mul_le_mul_left m h₁
  have hnv := Nat.mul_le_mul_left n h₂
  have hp : m*(p*l)+n*(p*u)=p*B := by rw [← hw]; ring
  omega

#print axioms coreUnimodularRoster149
#print axioms coreRadialCount149
end RectangularH3.FortyEight.SmallWide
