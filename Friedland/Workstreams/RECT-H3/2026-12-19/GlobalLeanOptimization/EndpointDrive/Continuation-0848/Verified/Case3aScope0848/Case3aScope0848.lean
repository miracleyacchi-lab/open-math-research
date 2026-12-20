import Plateau

namespace RectangularH3.Backwards107

/-- The exact proved Case 3a slice. The three small remaining f-values
are not included at this interface. -/
def sharedSpineCase3aHighHit0848 (a b c : ℕ) : Prop :=
  13 ≤ a ∧ L a b+10 ≤ deficit a b c ∧ 2*deficit a b c ≤ 3*b

theorem halfGuard_original_iff0848 (E b : ℕ) :
    2*(E-b) ≤ b ↔ 2*E ≤ 3*b := by omega

theorem case3a_partition_above_sixth0848 {a b c : ℕ}
    (ha : 13 ≤ a) (_h : L a b+1 < deficit a b c)
    (hh : 2*deficit a b c ≤ 3*b) :
    deficit a b c ≤ L a b+6 ∨
      (L a b+7 ≤ deficit a b c ∧ deficit a b c ≤ L a b+9) ∨
      sharedSpineCase3aHighHit0848 a b c := by
  unfold sharedSpineCase3aHighHit0848
  omega

theorem case3a_low_half_width0848 {a b c f : ℕ} (ha : 2 ≤ a)
    (hf : deficit a b c = L a b+f) :
    2*deficit a b c ≤ 3*b ↔ 2*(a-2+f) ≤ b := by
  unfold L at hf
  omega

#print axioms halfGuard_original_iff0848
#print axioms case3a_partition_above_sixth0848
#print axioms case3a_low_half_width0848
end RectangularH3.Backwards107
