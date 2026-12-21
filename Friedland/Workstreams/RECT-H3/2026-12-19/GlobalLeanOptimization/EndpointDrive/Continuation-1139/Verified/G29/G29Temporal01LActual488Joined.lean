import G29Temporal01LActual456Joined
import G29Temporal01LActual32At456Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem chrono456 :
    G29Temporal32At424_01L.lastTape = G29Temporal32At456_01L.firstTape ∧
    rowTape = G29Temporal32At456_01L.rowTape ∧ obsTape = G29Temporal32At456_01L.obsTape := ⟨rfl, rfl, rfl⟩

/-- Use the archived same-row/observer tape and exact time-456 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at456 :
    G29Temporal32At456_01L.at488Last = (exactScaled^488).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At456_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+456) := by
  have hrow (i : Fin remain) :
      G29Temporal32At456_01L.rowMass 16 (G29Temporal32At456_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At456_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At456_01L.X i
    change rowMass22 G29Temporal32At456_01L.X 16
      (G29Temporal32At456_01L.getRow i.val) = _ 
    rw [show G29Temporal32At456_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At456_01L.getRow expectedPacked getRow
        G29Temporal32At456_01L.readTape readTape
      rw [← chrono456.2.1]]
    exact h
  have hinitial : G29Temporal32At456_01L.at456Initial = G29Temporal32At424_01L.at456Last := by
    funext i
    unfold G29Temporal32At456_01L.at456Initial G29Temporal32At424_01L.at456Last G29Temporal32At456_01L.getFirst G29Temporal32At424_01L.getLast
      G29Temporal32At456_01L.readTape G29Temporal32At424_01L.readTape
    rw [chrono456.1]
  have hobs : G29Temporal32At456_01L.at456Observer = actualObserver := by
    funext i
    unfold G29Temporal32At456_01L.at456Observer actualObserver G29Temporal32At456_01L.getObs
      G29Temporal32At456_01L.readTape getObs readTape
    rw [← chrono456.2.2]
  obtain ⟨hstate,hm⟩ := G29Temporal32At456_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_four_hundred_fifty_six_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed488 (k : ℕ) : ZMod 1009 :=
  if k < 456 then observed456 k else G29Temporal32At456_01L.observed32 (k-456)

theorem first_four_hundred_eighty_eight_actual_joined :
    G29Temporal32At456_01L.at488Last = (exactScaled^488).mulVec actualInitial ∧
      ∀ k<488, observed488 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at456.1, fun k hk => ?_⟩
  by_cases h : k < 456
  · simpa only [observed488, if_pos h] using first_four_hundred_fifty_six_actual_joined.2 k h
  · simp only [observed488, if_neg h]
    have hm := next_thirty_two_actual_joined_at456.2 (k-456) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 456 ≤ k)] at hm

#print axioms first_four_hundred_eighty_eight_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
