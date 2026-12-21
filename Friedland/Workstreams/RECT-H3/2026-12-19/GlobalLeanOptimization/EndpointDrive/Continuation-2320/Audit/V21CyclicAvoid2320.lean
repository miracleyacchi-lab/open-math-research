import V21Forbidden2320
import Mathlib.Data.Nat.ModEq

namespace RectangularH3.V21Windows

open scoped BigOperators

theorem shifted_residue_injective2320 {D m : ℕ} (h : D≤m) (u : ℕ) :
    Function.Injective (fun j : Fin D => ((u+j.val)%m : ℤ)) := by
  intro j k hjk
  change (((u+j.val)%m : ℕ) : ℤ) = (((u+k.val)%m : ℕ) : ℤ) at hjk
  have he : u+j.val ≡ u+k.val [MOD m] := by
    show (u+j.val)%m=(u+k.val)%m
    exact_mod_cast hjk
  apply Fin.ext
  exact (he.add_left_cancel' u).eq_of_lt_of_lt (lt_of_lt_of_le j.isLt h) (lt_of_lt_of_le k.isLt h)

theorem cyclic_drift_cancels2320 {a : ℕ} (K : Fin a → ℤ) (f g : Equiv.Perm (Fin a)) :
    ∑ i, (K (f i)-K (g i)) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp f K, Equiv.sum_comp g K, sub_self]

/-- Uses precisely the new doubled comparison, with signed differences.
The mean/spread inputs refer to the original common cyclic coefficients. -/
theorem avoid_from_residue_envelope2320 {a D : ℕ}
    (hD : 0<D) (C K : Fin a → ℤ) (f g : Equiv.Perm (Fin a))
    (offset width : Fin a → ℕ)
    (hwidth : ∀ i, D≤width i)
    (hc : ∀ i, 0≤C i)
    (hd : ∀ i, -1≤K (f i)-K (g i))
    (S : ℤ) (hsum : 2*(∑ i, C i)≤S)
    (hguard : S < 2*(D:ℤ)*((D:ℤ)-a)) :
    ∃ l : Fin D, ∀ i, ¬
      (1≤((offset i+l.val)%width i : ℤ) ∧
       ((offset i+l.val)%width i : ℤ)≤(C i+D-1)/D+K (f i)-K (g i)) := by
  have hbudget : (a:ℤ)*D + ∑ i, C i < (D:ℤ)*D := by
    rw [mul_sub] at hguard
    linarith
  obtain ⟨l,h⟩ := some_legal_shift2320 hD C (fun i => K (f i)-K (g i))
    (fun (i : Fin a) (l : Fin D) => ((offset i+l.val)%width i : ℤ))
    hc hd (cyclic_drift_cancels2320 K f g)
    (fun i => shifted_residue_injective2320 (hwidth i) (offset i)) hbudget
  exact ⟨l,fun i => by simpa only [← add_sub_assoc] using h i⟩

#print axioms shifted_residue_injective2320
#print axioms cyclic_drift_cancels2320
#print axioms avoid_from_residue_envelope2320

end RectangularH3.V21Windows
