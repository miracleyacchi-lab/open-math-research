import G29Temporal01LActual744Joined
import G29Temporal01LActual32At744Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem chrono744 :
    G29Temporal32At712_01L.lastTape = G29Temporal32At744_01L.firstTape ∧
    rowTape = G29Temporal32At744_01L.rowTape ∧ obsTape = G29Temporal32At744_01L.obsTape := ⟨rfl, rfl, rfl⟩

/-- Use the archived same-row/observer tape and exact time-744 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at744 :
    G29Temporal32At744_01L.at776Last = (exactScaled^776).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At744_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+744) := by
  have hrow (i : Fin remain) :
      G29Temporal32At744_01L.rowMass 16 (G29Temporal32At744_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At744_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At744_01L.X i
    change rowMass22 G29Temporal32At744_01L.X 16
      (G29Temporal32At744_01L.getRow i.val) = _ 
    rw [show G29Temporal32At744_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At744_01L.getRow expectedPacked getRow
        G29Temporal32At744_01L.readTape readTape
      rw [← chrono744.2.1]]
    exact h
  have hinitial : G29Temporal32At744_01L.at744Initial = G29Temporal32At712_01L.at744Last := by
    funext i
    unfold G29Temporal32At744_01L.at744Initial G29Temporal32At712_01L.at744Last G29Temporal32At744_01L.getFirst G29Temporal32At712_01L.getLast
      G29Temporal32At744_01L.readTape G29Temporal32At712_01L.readTape
    rw [chrono744.1]
  have hobs : G29Temporal32At744_01L.at744Observer = actualObserver := by
    funext i
    unfold G29Temporal32At744_01L.at744Observer actualObserver G29Temporal32At744_01L.getObs
      G29Temporal32At744_01L.readTape getObs readTape
    rw [← chrono744.2.2]
  obtain ⟨hstate,hm⟩ := G29Temporal32At744_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_seven_hundred_forty_four_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed776 (k : ℕ) : ZMod 1009 :=
  if k < 744 then observed744 k else G29Temporal32At744_01L.observed32 (k-744)

theorem first_seven_hundred_seventy_six_actual_joined :
    G29Temporal32At744_01L.at776Last = (exactScaled^776).mulVec actualInitial ∧
      ∀ k<776, observed776 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at744.1, fun k hk => ?_⟩
  by_cases h : k < 744
  · simpa only [observed776, if_pos h] using first_seven_hundred_forty_four_actual_joined.2 k h
  · simp only [observed776, if_neg h]
    have hm := next_thirty_two_actual_joined_at744.2 (k-744) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 744 ≤ k)] at hm

#print axioms first_seven_hundred_seventy_six_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
