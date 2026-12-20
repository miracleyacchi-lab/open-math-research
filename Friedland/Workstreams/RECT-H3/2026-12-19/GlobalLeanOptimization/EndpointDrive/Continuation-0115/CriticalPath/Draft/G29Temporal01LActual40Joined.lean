import G29Temporal01LActual8Joined
import G29Temporal01LActual32At8Core
import G29Temporal01LBoundary40

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Use the archived same-row/observer tape and exact time-eight boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined :
    G29Temporal32At8_01L.at40Last = (exactScaled^40).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At8_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+8) := by
  have hrow (i : Fin remain) :
      G29Temporal32At8_01L.rowMass 16 (G29Temporal32At8_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At8_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At8_01L.X i
    change rowMass22 G29Temporal32At8_01L.X 16
      (G29Temporal32At8_01L.getRow i.val) = _ 
    rw [show G29Temporal32At8_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At8_01L.getRow expectedPacked getRow
        G29Temporal32At8_01L.readTape readTape
      rw [← temporal01L_adjacent_tapes.2.1]]
    exact h
  have hinitial : G29Temporal32At8_01L.at8Initial = actualLast8 := by
    funext i
    exact congrArg (fun x : ℕ => (x : ZMod 1009)) (temporal01L_boundary_at8 i.val).symm
  have hobs : G29Temporal32At8_01L.at8Observer = actualObserver := by
    funext i
    unfold G29Temporal32At8_01L.at8Observer actualObserver G29Temporal32At8_01L.getObs
      G29Temporal32At8_01L.readTape getObs readTape
    rw [← temporal01L_adjacent_tapes.2.2.1]
  obtain ⟨hstate,hm⟩ := G29Temporal32At8_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_eight_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

/-- The complete prefix of the same actual matrix, with the split hidden from its consumers. -/
def observed40 (k : ℕ) : ZMod 1009 :=
  if k < 8 then observed8 k else G29Temporal32At8_01L.observed32 (k-8)

theorem first_forty_actual_joined :
    G29Temporal32At8_01L.at40Last = (exactScaled^40).mulVec actualInitial ∧
      ∀ k<40, observed40 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined.1, fun k hk => ?_⟩
  by_cases h : k < 8
  · simpa only [observed40, if_pos h] using first_eight_actual_joined.2 k h
  · simp only [observed40, if_neg h]
    have hm := next_thirty_two_actual_joined.2 (k-8) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 8 ≤ k)] at hm

#print axioms first_forty_actual_joined
#print axioms next_thirty_two_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
