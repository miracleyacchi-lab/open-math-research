import G29C1000Actual
import G29C1032Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Use the archived same-row/observer tape and exact time-1000 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at1000 :
    G29Temporal32At1000_01L.at1032Last = (exactScaled^1032).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At1000_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+1000) := by
  have hrow (i : Fin remain) :
      G29Temporal32At1000_01L.rowMass 16 (G29Temporal32At1000_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At1000_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At1000_01L.X i
    change rowMass22 G29Temporal32At1000_01L.X 16
      (G29Temporal32At1000_01L.getRow i.val) = _ 
    exact h
  have hinitial : G29Temporal32At1000_01L.at1000Initial = G29Temporal32At968_01L.at1000Last := rfl
  have hobs : G29Temporal32At1000_01L.at1000Observer = actualObserver := rfl
  obtain ⟨hstate,hm⟩ := G29Temporal32At1000_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_one_thousand_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed1032 (k : ℕ) : ZMod 1009 :=
  if k < 1000 then observed1000 k else G29Temporal32At1000_01L.observed32 (k-1000)

theorem first_one_thousand_thirty_two_actual_joined :
    G29Temporal32At1000_01L.at1032Last = (exactScaled^1032).mulVec actualInitial ∧
      ∀ k<1032, observed1032 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at1000.1, fun k hk => ?_⟩
  by_cases h : k < 1000
  · simpa only [observed1032, if_pos h] using first_one_thousand_actual_joined.2 k h
  · simp only [observed1032, if_neg h]
    have hm := next_thirty_two_actual_joined_at1000.2 (k-1000) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1000 ≤ k)] at hm

#print axioms first_one_thousand_thirty_two_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
