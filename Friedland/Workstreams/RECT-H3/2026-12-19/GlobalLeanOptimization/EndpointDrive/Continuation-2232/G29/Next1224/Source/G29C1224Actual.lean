import G29C1192Actual
import G29C1224Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Use the archived same-row/observer tape and exact time-1192 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at1192 :
    G29Temporal32At1192_01L.at1224Last = (exactScaled^1224).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At1192_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+1192) := by
  have hrow (i : Fin remain) :
      G29Temporal32At1192_01L.rowMass 16 (G29Temporal32At1192_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At1192_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At1192_01L.X i
    change rowMass22 G29Temporal32At1192_01L.X 16
      (G29Temporal32At1192_01L.getRow i.val) = _ 
    exact h
  have hinitial : G29Temporal32At1192_01L.at1192Initial = G29Temporal32At1160_01L.at1192Last := rfl
  have hobs : G29Temporal32At1192_01L.at1192Observer = actualObserver := rfl
  obtain ⟨hstate,hm⟩ := G29Temporal32At1192_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_one_thousand_one_hundred_ninety_two_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed1224 (k : ℕ) : ZMod 1009 :=
  if k < 1192 then observed1192 k else G29Temporal32At1192_01L.observed32 (k-1192)

theorem first_one_thousand_two_hundred_twenty_four_actual_joined :
    G29Temporal32At1192_01L.at1224Last = (exactScaled^1224).mulVec actualInitial ∧
      ∀ k<1224, observed1224 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at1192.1, fun k hk => ?_⟩
  by_cases h : k < 1192
  · simpa only [observed1224, if_pos h] using first_one_thousand_one_hundred_ninety_two_actual_joined.2 k h
  · simp only [observed1224, if_neg h]
    have hm := next_thirty_two_actual_joined_at1192.2 (k-1192) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1192 ≤ k)] at hm

#print axioms first_one_thousand_two_hundred_twenty_four_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
