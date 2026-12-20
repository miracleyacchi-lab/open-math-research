namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem third_actual_matching_owner_width_next {a b : ℕ} (ha : 4≤a) (hab : a≤b) :
    2 * (expected a b (a+b+1)/(a+b+1)) ≤ a := by
  let c := a+b+1
  let D := a+b+c-2
  let U := (a*c+1)/2
  let R := expected a b c
  let t := R/c
  have hc : 2≤c := by dsimp [c]; omega
  have hD : 0<D := by dsimp [D,c]; omega
  have hDb : 2*b≤D := by dsimp [D,c]; omega
  have hU : a*c≤2*U := by dsimp [U]; omega
  have hU' : 2*U≤a*c+1 := by dsimp [U]; omega
  have hRU : R≤U := by
    change (a*b*c) ⌈/⌉ D≤U
    apply (ceilDiv_le_iff_le_mul hD).mpr
    calc
      a*b*c = (a*c)*b := by ac_rfl
      _ ≤ (2*U)*b := Nat.mul_le_mul_right _ hU
      _ = (2*b)*U := by ac_rfl
      _ ≤ D*U := Nat.mul_le_mul_right _ hDb
  have ht : c*t≤R := Nat.mul_div_le _ _
  change 2*t≤a
  by_contra! hu
  have hv : (a+1)*c ≤ (2*t)*c :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul,show (2*t)*c=2*(c*t) by ac_rfl] at hv
  omega

theorem third_actual_matching_residue_grid_next {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b)
    (h : a*b % ((a+b-2)+(a+b+1)) ≤ 2 ∨
      a*b % ((a+b-2)+(a+b+1))+1 = (a+b-2)+(a+b+1)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) :=
  third_gap_canonical_matching_grid104 ha hab (third_actual_matching_owner_width_next ha hab)
    (Nat.mul_div_le _ _) ((matching_residue_actual_next ha hab).mpr h)
end RectangularH3.EarlyTransport46

namespace RectangularH3.Backwards107
open EarlyTransport46
def thirdMatchingResidueHitNext : Scope :=
  fun a b c => c = a+b+1 ∧
    (a*b % ((a+b-2)+(a+b+1)) ≤ 2 ∨
      a*b % ((a+b-2)+(a+b+1))+1 = (a+b-2)+(a+b+1))
theorem thirdMatchingResidueValid_next : Valid thirdMatchingResidueHitNext := by
  rintro a b c hs ⟨rfl,hr⟩
  exact third_actual_matching_residue_grid_next hs.first hs.ordered₁ hr
theorem official_after_finite_negative_387_and_matching_ends_next :
    H3Exact ↔ Ends (afterHit (afterHit full finiteNegative387HitNext) thirdMatchingResidueHitNext) :=
  official_after_finite_negative_387_ends_next.trans
    ((all_iff_ends.symm.trans (afterHit_iff thirdMatchingResidueValid_next)).trans all_iff_ends)

theorem remaining_third_matching_residue_next {P : Scope} {a b : ℕ}
    (h : afterHit P thirdMatchingResidueHitNext a b (a+b+1)) :
    3 ≤ a*b % ((a+b-2)+(a+b+1)) ∧
      a*b % ((a+b-2)+(a+b+1))+2 ≤ (a+b-2)+(a+b+1) := by
  let D := (a+b-2)+(a+b+1)
  let r := a*b % D
  have hd : 0 < D := by dsimp [D]; omega
  have hr := Nat.mod_lt (a*b) hd
  have hnot : ¬(r≤2 ∨ r+1=D) := fun hm => h.2.2 ⟨rfl,hm⟩
  change 3 ≤ r ∧ r+2 ≤ D
  omega
end RectangularH3.Backwards107
