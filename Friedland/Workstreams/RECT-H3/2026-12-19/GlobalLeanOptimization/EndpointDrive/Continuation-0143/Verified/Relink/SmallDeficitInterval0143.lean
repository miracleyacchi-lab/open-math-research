import DeficitRoute0013
namespace RectangularH3

def smallDeficitStart0143 (a b : Nat) : Nat :=
  (((a-3)*b-1)*L a b)/(3*b+1)+1

theorem small_deficit_lower_iff0143 {a b c : Nat} (hs : Strict a b c) :
    deficit a b c ≤ 3*b ↔ smallDeficitStart0143 a b ≤ c := by
  rw [small_deficit_gate0013 hs, smallDeficitStart0143, Nat.mul_comm (3*b+1) c, ← Nat.div_lt_iff_lt_mul (by omega : 0<3*b+1)]
  omega

theorem small_deficit_strict_interval0143 {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b) :
    (Strict a b c ∧ deficit a b c ≤ 3*b) ↔
      max (b+1) (smallDeficitStart0143 a b) ≤ c ∧ c ≤ Upper a b - 1 := by
  constructor
  · rintro ⟨hs,hE⟩
    exact ⟨max_le (by have := hs.ordered₂; omega) ((small_deficit_lower_iff0143 hs).mp hE),
      by have := hs.upper; omega⟩
  · rintro ⟨hl,hu⟩
    have hbc : b+1 ≤ c := (le_max_left _ _).trans hl
    have hc : c < Upper a b := by omega
    let hs : Strict a b c := ⟨ha,hb,by omega,hc⟩
    exact ⟨hs,(small_deficit_lower_iff0143 hs).mpr ((le_max_right _ _).trans hl)⟩

/-- The exact suffix refines a scope without claiming that the scope or its
    Cap condition is monotone. The same last-axis parameter is used in Q. -/
theorem small_deficit_residual_interval0143 {Q : Nat → Nat → Nat → Prop}
    {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b) :
    (Strict a b c ∧ deficit a b c ≤ 3*b ∧ Q a b c) ↔
      max (b+1) (smallDeficitStart0143 a b) ≤ c ∧ c ≤ Upper a b - 1 ∧ Q a b c := by
  constructor
  · rintro ⟨hs,hE,hQ⟩
    obtain ⟨hlo,hhi⟩ := (small_deficit_strict_interval0143 ha hb).mp ⟨hs,hE⟩
    exact ⟨hlo,hhi,hQ⟩
  · rintro ⟨hlo,hhi,hQ⟩
    obtain ⟨hs,hE⟩ := (small_deficit_strict_interval0143 ha hb).mpr ⟨hlo,hhi⟩
    exact ⟨hs,hE,hQ⟩

theorem small_deficit_monotone_on_strict0143 {a b c c' : Nat}
    (hs : Strict a b c) (hs' : Strict a b c') (hcc : c ≤ c')
    (hE : deficit a b c ≤ 3*b) : deficit a b c' ≤ 3*b :=
  (small_deficit_lower_iff0143 hs').mpr (((small_deficit_lower_iff0143 hs).mp hE).trans hcc)

#print axioms small_deficit_lower_iff0143
#print axioms small_deficit_strict_interval0143
#print axioms small_deficit_residual_interval0143
#print axioms small_deficit_monotone_on_strict0143
end RectangularH3
