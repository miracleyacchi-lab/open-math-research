import G29Temporal01LActual904Joined
import G29C936CoreAll

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Use the archived same-row/observer tape and exact time-904 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at904 :
    G29Temporal32At904_01L.at936Last = (exactScaled^936).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At904_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+904) := by
  have hrow (i : Fin remain) :
      G29Temporal32At904_01L.rowMass 16 (G29Temporal32At904_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At904_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At904_01L.X i
    change rowMass22 G29Temporal32At904_01L.X 16
      (G29Temporal32At904_01L.getRow i.val) = _ 
    exact h
  have hinitial : G29Temporal32At904_01L.at904Initial = G29Temporal32At872_01L.at904Last := rfl
  have hobs : G29Temporal32At904_01L.at904Observer = actualObserver := rfl
  obtain ⟨hstate,hm⟩ := G29Temporal32At904_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_nine_hundred_four_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed936 (k : ℕ) : ZMod 1009 :=
  if k < 904 then observed904 k else G29Temporal32At904_01L.observed32 (k-904)

theorem first_nine_hundred_thirty_six_actual_joined :
    G29Temporal32At904_01L.at936Last = (exactScaled^936).mulVec actualInitial ∧
      ∀ k<936, observed936 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at904.1, fun k hk => ?_⟩
  by_cases h : k < 904
  · simpa only [observed936, if_pos h] using first_nine_hundred_four_actual_joined.2 k h
  · simp only [observed936, if_neg h]
    have hm := next_thirty_two_actual_joined_at904.2 (k-904) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 904 ≤ k)] at hm

#print axioms first_nine_hundred_thirty_six_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
