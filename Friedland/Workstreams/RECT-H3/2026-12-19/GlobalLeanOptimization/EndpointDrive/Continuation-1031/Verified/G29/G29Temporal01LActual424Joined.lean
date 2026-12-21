import G29Temporal01LActual392Joined
import G29Temporal01LActual32At392Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem chrono392 :
    G29Temporal32At360_01L.lastTape = G29Temporal32At392_01L.firstTape ∧
    rowTape = G29Temporal32At392_01L.rowTape ∧ obsTape = G29Temporal32At392_01L.obsTape := ⟨rfl, rfl, rfl⟩

/-- Use the archived same-row/observer tape and exact time-392 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at392 :
    G29Temporal32At392_01L.at424Last = (exactScaled^424).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At392_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+392) := by
  have hrow (i : Fin remain) :
      G29Temporal32At392_01L.rowMass 16 (G29Temporal32At392_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At392_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At392_01L.X i
    change rowMass22 G29Temporal32At392_01L.X 16
      (G29Temporal32At392_01L.getRow i.val) = _ 
    rw [show G29Temporal32At392_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At392_01L.getRow expectedPacked getRow
        G29Temporal32At392_01L.readTape readTape
      rw [← chrono392.2.1]]
    exact h
  have hinitial : G29Temporal32At392_01L.at392Initial = G29Temporal32At360_01L.at392Last := by
    funext i
    unfold G29Temporal32At392_01L.at392Initial G29Temporal32At360_01L.at392Last G29Temporal32At392_01L.getFirst G29Temporal32At360_01L.getLast
      G29Temporal32At392_01L.readTape G29Temporal32At360_01L.readTape
    rw [chrono392.1]
  have hobs : G29Temporal32At392_01L.at392Observer = actualObserver := by
    funext i
    unfold G29Temporal32At392_01L.at392Observer actualObserver G29Temporal32At392_01L.getObs
      G29Temporal32At392_01L.readTape getObs readTape
    rw [← chrono392.2.2]
  obtain ⟨hstate,hm⟩ := G29Temporal32At392_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_three_hundred_ninety_two_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed424 (k : ℕ) : ZMod 1009 :=
  if k < 392 then observed392 k else G29Temporal32At392_01L.observed32 (k-392)

theorem first_four_hundred_twenty_four_actual_joined :
    G29Temporal32At392_01L.at424Last = (exactScaled^424).mulVec actualInitial ∧
      ∀ k<424, observed424 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at392.1, fun k hk => ?_⟩
  by_cases h : k < 392
  · simpa only [observed424, if_pos h] using first_three_hundred_ninety_two_actual_joined.2 k h
  · simp only [observed424, if_neg h]
    have hm := next_thirty_two_actual_joined_at392.2 (k-392) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 392 ≤ k)] at hm

#print axioms first_four_hundred_twenty_four_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
