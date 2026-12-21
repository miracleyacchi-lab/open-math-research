import G29Temporal01LActual424Joined
import G29Temporal01LActual32At424Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem chrono424 :
    G29Temporal32At392_01L.lastTape = G29Temporal32At424_01L.firstTape ∧
    rowTape = G29Temporal32At424_01L.rowTape ∧ obsTape = G29Temporal32At424_01L.obsTape := ⟨rfl, rfl, rfl⟩

/-- Use the archived same-row/observer tape and exact time-424 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at424 :
    G29Temporal32At424_01L.at456Last = (exactScaled^456).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At424_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+424) := by
  have hrow (i : Fin remain) :
      G29Temporal32At424_01L.rowMass 16 (G29Temporal32At424_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At424_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At424_01L.X i
    change rowMass22 G29Temporal32At424_01L.X 16
      (G29Temporal32At424_01L.getRow i.val) = _ 
    rw [show G29Temporal32At424_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At424_01L.getRow expectedPacked getRow
        G29Temporal32At424_01L.readTape readTape
      rw [← chrono424.2.1]]
    exact h
  have hinitial : G29Temporal32At424_01L.at424Initial = G29Temporal32At392_01L.at424Last := by
    funext i
    unfold G29Temporal32At424_01L.at424Initial G29Temporal32At392_01L.at424Last G29Temporal32At424_01L.getFirst G29Temporal32At392_01L.getLast
      G29Temporal32At424_01L.readTape G29Temporal32At392_01L.readTape
    rw [chrono424.1]
  have hobs : G29Temporal32At424_01L.at424Observer = actualObserver := by
    funext i
    unfold G29Temporal32At424_01L.at424Observer actualObserver G29Temporal32At424_01L.getObs
      G29Temporal32At424_01L.readTape getObs readTape
    rw [← chrono424.2.2]
  obtain ⟨hstate,hm⟩ := G29Temporal32At424_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_four_hundred_twenty_four_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed456 (k : ℕ) : ZMod 1009 :=
  if k < 424 then observed424 k else G29Temporal32At424_01L.observed32 (k-424)

theorem first_four_hundred_fifty_six_actual_joined :
    G29Temporal32At424_01L.at456Last = (exactScaled^456).mulVec actualInitial ∧
      ∀ k<456, observed456 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at424.1, fun k hk => ?_⟩
  by_cases h : k < 424
  · simpa only [observed456, if_pos h] using first_four_hundred_twenty_four_actual_joined.2 k h
  · simp only [observed456, if_neg h]
    have hm := next_thirty_two_actual_joined_at424.2 (k-424) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 424 ≤ k)] at hm

#print axioms first_four_hundred_fifty_six_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
