import G29C1096Actual
import G29C1128Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Use the archived same-row/observer tape and exact time-1096 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at1096 :
    G29Temporal32At1096_01L.at1128Last = (exactScaled^1128).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At1096_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+1096) := by
  have hrow (i : Fin remain) :
      G29Temporal32At1096_01L.rowMass 16 (G29Temporal32At1096_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At1096_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At1096_01L.X i
    change rowMass22 G29Temporal32At1096_01L.X 16
      (G29Temporal32At1096_01L.getRow i.val) = _ 
    exact h
  have hinitial : G29Temporal32At1096_01L.at1096Initial = G29Temporal32At1064_01L.at1096Last := rfl
  have hobs : G29Temporal32At1096_01L.at1096Observer = actualObserver := rfl
  obtain ⟨hstate,hm⟩ := G29Temporal32At1096_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_one_thousand_ninety_six_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed1128 (k : ℕ) : ZMod 1009 :=
  if k < 1096 then observed1096 k else G29Temporal32At1096_01L.observed32 (k-1096)

theorem first_one_thousand_one_hundred_twenty_eight_actual_joined :
    G29Temporal32At1096_01L.at1128Last = (exactScaled^1128).mulVec actualInitial ∧
      ∀ k<1128, observed1128 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at1096.1, fun k hk => ?_⟩
  by_cases h : k < 1096
  · simpa only [observed1128, if_pos h] using first_one_thousand_ninety_six_actual_joined.2 k h
  · simp only [observed1128, if_neg h]
    have hm := next_thirty_two_actual_joined_at1096.2 (k-1096) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1096 ≤ k)] at hm

#print axioms first_one_thousand_one_hundred_twenty_eight_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
