import Case3aLowRoute
import Case3aD9Joined1031

namespace RectangularH3.Backwards107
open scoped Nat

/-- Same-rank projection of the literal D9 right endpoint. -/
def case3aD9FixedRankHit1031 (a b c : ℕ) : Prop :=
  a = 13 ∧ b = 40 ∧ c ≤ 391 ∧ expected a b c = 460

theorem valid_case3a_d9_fixed_rank_1031 {a b c : ℕ} :
    Strict a b c → case3aD9FixedRankHit1031 a b c → GridSpan a b c (expected a b c) := by
  intro _ h
  rcases h with ⟨rfl,rfl,hc,hr⟩
  exact case3a_from_fixed_rank_endpoint hc hr Case3aD9.grid_13_40_391_1015

theorem case3a_d9_rank_iff_1031 (c : ℕ) :
    expected 13 40 c = 460 ↔ 384 ≤ c ∧ c ≤ 391 := by
  let d := 53+c-2
  have hd : 0 < d := by dsimp [d]; omega
  have h1 : expected 13 40 c ≤ 459 ↔ 520*c ≤ d*459 := by
    change 520*c ⌈/⌉ d ≤ 459 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  have h2 : expected 13 40 c ≤ 460 ↔ 520*c ≤ d*460 := by
    change 520*c ⌈/⌉ d ≤ 460 ↔ _
    exact ceilDiv_le_iff_le_mul hd
  dsimp [d] at h1 h2
  omega

theorem case3a_d9_hit_of_384_le_le_391_1031 {c : ℕ} (hl : 384 ≤ c) (hu : c ≤ 391) :
    case3aD9FixedRankHit1031 13 40 c :=
  ⟨rfl,rfl,hu,(case3a_d9_rank_iff_1031 c).mpr ⟨hl,hu⟩⟩

theorem case3a_d9_grid_384_through_391_1031 {c : ℕ} (hl : 384 ≤ c) (hu : c ≤ 391) :
    GridSpan 13 40 c (expected 13 40 c) := by
  have hh := case3a_d9_hit_of_384_le_le_391_1031 hl hu
  exact case3a_from_fixed_rank_endpoint hh.2.2.1 hh.2.2.2 Case3aD9.grid_13_40_391_1015

#print axioms valid_case3a_d9_fixed_rank_1031
#print axioms case3a_d9_grid_384_through_391_1031
end RectangularH3.Backwards107
