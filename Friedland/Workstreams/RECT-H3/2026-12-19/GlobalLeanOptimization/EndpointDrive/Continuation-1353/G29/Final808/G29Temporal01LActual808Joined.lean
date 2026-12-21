import G29Temporal01LActual776Joined
import G29Temporal01LActual32At776Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem chrono776 :
    G29Temporal32At744_01L.lastTape = G29Temporal32At776_01L.firstTape ∧
    rowTape = G29Temporal32At776_01L.rowTape ∧ obsTape = G29Temporal32At776_01L.obsTape := ⟨rfl, rfl, rfl⟩

/-- Use the archived same-row/observer tape and exact time-776 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at776 :
    G29Temporal32At776_01L.at808Last = (exactScaled^808).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At776_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+776) := by
  have hrow (i : Fin remain) :
      G29Temporal32At776_01L.rowMass 16 (G29Temporal32At776_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At776_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At776_01L.X i
    change rowMass22 G29Temporal32At776_01L.X 16
      (G29Temporal32At776_01L.getRow i.val) = _ 
    rw [show G29Temporal32At776_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At776_01L.getRow expectedPacked getRow
        G29Temporal32At776_01L.readTape readTape
      rw [← chrono776.2.1]]
    exact h
  have hinitial : G29Temporal32At776_01L.at776Initial = G29Temporal32At744_01L.at776Last := by
    funext i
    unfold G29Temporal32At776_01L.at776Initial G29Temporal32At744_01L.at776Last G29Temporal32At776_01L.getFirst G29Temporal32At744_01L.getLast
      G29Temporal32At776_01L.readTape G29Temporal32At744_01L.readTape
    rw [chrono776.1]
  have hobs : G29Temporal32At776_01L.at776Observer = actualObserver := by
    funext i
    unfold G29Temporal32At776_01L.at776Observer actualObserver G29Temporal32At776_01L.getObs
      G29Temporal32At776_01L.readTape getObs readTape
    rw [← chrono776.2.2]
  obtain ⟨hstate,hm⟩ := G29Temporal32At776_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_seven_hundred_seventy_six_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed808 (k : ℕ) : ZMod 1009 :=
  if k < 776 then observed776 k else G29Temporal32At776_01L.observed32 (k-776)

theorem first_eight_hundred_eight_actual_joined :
    G29Temporal32At776_01L.at808Last = (exactScaled^808).mulVec actualInitial ∧
      ∀ k<808, observed808 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at776.1, fun k hk => ?_⟩
  by_cases h : k < 776
  · simpa only [observed808, if_pos h] using first_seven_hundred_seventy_six_actual_joined.2 k h
  · simp only [observed808, if_neg h]
    have hm := next_thirty_two_actual_joined_at776.2 (k-776) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 776 ≤ k)] at hm

#print axioms first_eight_hundred_eight_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
