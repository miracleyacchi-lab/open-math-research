import Plateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RectangularH3.Backwards107
open scoped Nat

private theorem outside_impossible_of_budget {a b : ℕ} (h2 : 2 ≤ a+b)
    (h : (a+b-2+7) * (2*(a+b)-1) ≤ a*b*(a+b-2)) :
    a+b-2+7 ≤ deficit a b (a+b+1) := by
  let L := a+b-2
  let c := a+b+1
  let D := 2*(a+b)-1
  have hD : D=L+c := by dsimp [D,L,c]; omega
  have hd : 0<D := by dsimp [D]; omega
  change (L+7)*D ≤ a*b*L at h
  have hs : L+7≤a*b := by
    by_contra! hn
    have hm := Nat.mul_lt_mul_of_pos_right hn hd
    have hk : a*b*L≤a*b*D := Nat.mul_le_mul_left _ (by omega)
    exact (not_lt_of_ge (h.trans hk)) hm
  have hn : a*b*c + (L+7)*D ≤ a*b*D := by
    calc
      _ ≤ a*b*c + a*b*L := Nat.add_le_add_left h _
      _ = a*b*L + a*b*c := Nat.add_comm _ _
      _ = a*b*(L+c) := (Nat.mul_add _ _ _).symm
      _ = a*b*D := congrArg (fun n : ℕ => a*b*n) hD.symm
  have hR : expected a b c ≤ a*b-(L+7) := by
    unfold expected
    have he : a+b+c-2 = D := by dsimp [c,D]; omega
    rw [he]
    apply (ceilDiv_le_iff_le_mul hd).mpr
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm D (a*b), Nat.mul_comm D (L+7)]
    omega
  change L+7 ≤ a*b-expected a b c
  omega

/-- The third-gap small-deficit half of Archive.outside really leaves only
five small forms beyond the already sealed a=4 axis. -/
theorem third_archive_outside_five_forms_next {a b : ℕ}
    (ha : 4≤a) (hab : a≤b)
    (h : a=4 ∨ deficit a b (a+b+1)≤a+b-2+6) :
    a=4 ∨ (a=5 ∧ b≤8) ∨ (a=6 ∧ b=6) := by
  rcases h with h4|hs
  · exact Or.inl h4
  by_cases h4 : a=4
  · exact Or.inl h4
  by_cases h5 : a=5 ∧ b≤8
  · exact Or.inr (Or.inl h5)
  by_cases h6 : a=6 ∧ b=6
  · exact Or.inr (Or.inr h6)
  exfalso
  have h2 : 2≤a+b := by omega
  apply (not_le_of_gt (by omega : a+b-2+6 < a+b-2+7)) 
    ((outside_impossible_of_budget h2 ?_).trans hs)
  let L := a+b-2
  have hsum : a+b=L+2 := by dsimp [L]; omega
  have hD : 2*(a+b)-1 = 2*L+3 := by omega
  rw [hD]
  change (L+7)*(2*L+3) ≤ a*b*L
  have hsumZ : (a:ℤ)+(b:ℤ)=(L:ℤ)+2 := by exact_mod_cast hsum
  apply Int.ofNat_le.mp
  push_cast
  by_cases h7 : 7≤a
  · have hL : 12≤L := by omega
    have haZ : (7:ℤ)≤a := by exact_mod_cast h7
    have hbZ : (7:ℤ)≤b := by exact_mod_cast (h7.trans hab)
    have hLZ : (12:ℤ)≤L := by exact_mod_cast hL
    have hbnd : 7*(L:ℤ)-35 ≤ (a:ℤ)*b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haZ) (sub_nonneg.mpr hbZ)]
    calc
      _ ≤ (7*(L:ℤ)-35)*L := by nlinarith [sq_nonneg ((L:ℤ)-12)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hbnd (Int.natCast_nonneg L)
  by_cases haxis5 : a=5
  · have h9b : 9≤b := by omega
    have hL : 12≤L := by omega
    have hLZ : (12:ℤ)≤L := by exact_mod_cast hL
    subst a
    norm_num at hsumZ ⊢
    have hbL : (b:ℤ) = (L:ℤ)-3 := by linarith
    rw [hbL]
    nlinarith [sq_nonneg ((L:ℤ)-12)]
  have ha6 : a=6 := by omega
  have h7b : 7≤b := by omega
  have hL : 11≤L := by omega
  have hLZ : (11:ℤ)≤L := by exact_mod_cast hL
  subst a
  norm_num at hsumZ ⊢
  have hbL : (b:ℤ) = (L:ℤ)-4 := by linarith
  rw [hbL]
  nlinarith [sq_nonneg ((L:ℤ)-11)]

#print axioms third_archive_outside_five_forms_next
end RectangularH3.Backwards107
