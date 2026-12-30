import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum

/-! Source-only always-delta cast from the inherited NAT flag theorem at
    L0=l−δ to the exact signed (49) arithmetic interface. No assumption
    δ≤l−w; truncation can only strengthen the signed inequality. No
    live-H geometric bound is asserted here. -/
namespace RectangularH3.DotFiniteNarrow2039

theorem signed49_of_nat_loss2039 {l E w g D δ : ℕ}
    (pe : w+g≤E)
    (nat : D+g*((l-δ)-w)≤w*(E-(w+g))) :
    (D:ℤ)+g*((l:ℤ)-w-δ)≤w*((E:ℤ)-(w+g)) := by
  have sub : (l:ℤ)-w-δ≤((l-δ-w:ℕ):ℤ) := by omega
  have g0 : (0:ℤ)≤g := by omega
  have castNat :
      (D:ℤ)+(g:ℤ)*((l-δ-w:ℕ):ℤ)≤(w:ℤ)*((E-(w+g):ℕ):ℤ) := by
    exact_mod_cast nat
  have castE : ((E-(w+g):ℕ):ℤ)=(E:ℤ)-((w:ℤ)+(g:ℤ)) := by
    rw [Nat.cast_sub pe,Nat.cast_add]
  calc
    (D:ℤ)+g*((l:ℤ)-w-δ) ≤ (D:ℤ)+g*((l-δ-w:ℕ):ℤ) :=
      add_le_add (le_refl (D:ℤ)) (mul_le_mul_of_nonneg_left sub g0)
    _ ≤ (w:ℤ)*((E-(w+g):ℕ):ℤ) := castNat
    _ = w*((E:ℤ)-(w+g)) := by rw [castE]

/-- Use the same enlarged peak p and g=p−w; no independent enlarged rank. -/
theorem signed49_of_same_peak_nat_loss2039 {l E w p D δ : ℕ}
    (wp : w≤p) (pe : p≤E)
    (nat : D+(p-w)*((l-δ)-w)≤w*(E-p)) :
    (D:ℤ)+(p-w:ℕ)*((l:ℤ)-w-δ)≤w*((E:ℤ)-(w+(p-w:ℕ))) := by
  have same : w+(p-w)=p := Nat.add_sub_of_le wp
  apply signed49_of_nat_loss2039
  · rwa [same]
  · rwa [same]

#print axioms signed49_of_nat_loss2039
#print axioms signed49_of_same_peak_nat_loss2039
end RectangularH3.DotFiniteNarrow2039
