import ShortTenNarrow39
import ElevenAllShort27

/-! Two full short families over unbounded widths.  Strictness is
automatic up to and including the diagonal L.  No certificate, residual
membership, third-axis ceiling or independent grid choices are inputs. -/
namespace RectangularH3.SubmissionWave39

theorem ordered_short_strict {a b c : ℕ} (ha : 4 ≤ a) (hab : a ≤ b)
    (hbc : b < c) (hc : c ≤ a + b - 2) : Strict a b c := by
  refine ⟨ha, hab, hbc, ?_⟩
  have hmul : 3 * (b - 1) ≤ (a - 1) * (b - 1) :=
    Nat.mul_le_mul_right (b - 1) (by omega)
  unfold Upper
  omega

theorem ten_eleven_short {a b c : ℕ} (ha : 10 ≤ a) (ha' : a ≤ 11)
    (hab : a ≤ b) (hbc : b < c) (hc : c ≤ a + b - 2) :
    GridSpan a b c (expected a b c) := by
  have hs := ordered_short_strict (a:=a) (by omega) hab hbc hc
  have h : a = 10 ∨ a = 11 := by omega
  rcases h with rfl | rfl
  · exact ten_all_short hs hc
  · exact SubmissionWave27.eleven_all_short27 hs hc

#print axioms ten_eleven_short
end RectangularH3.SubmissionWave39
