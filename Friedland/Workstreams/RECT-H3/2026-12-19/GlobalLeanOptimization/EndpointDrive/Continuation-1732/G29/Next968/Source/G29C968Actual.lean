import G29C936Actual
import G29C968Core

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Use the archived same-row/observer tape and exact time-936 boundary:
the second chunk is attached to the same physical residue, without a reset. -/
theorem next_thirty_two_actual_joined_at936 :
    G29Temporal32At936_01L.at968Last = (exactScaled^968).mulVec actualInitial ∧
      ∀ k<32, G29Temporal32At936_01L.observed32 k =
        moments exactScaled actualObserver actualInitial (k+936) := by
  have hrow (i : Fin remain) :
      G29Temporal32At936_01L.rowMass 16 (G29Temporal32At936_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At936_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At936_01L.X i
    change rowMass22 G29Temporal32At936_01L.X 16
      (G29Temporal32At936_01L.getRow i.val) = _ 
    exact h
  have hinitial : G29Temporal32At936_01L.at936Initial = G29Temporal32At904_01L.at936Last := rfl
  have hobs : G29Temporal32At936_01L.at936Observer = actualObserver := rfl
  obtain ⟨hstate,hm⟩ := G29Temporal32At936_01L.next_thirty_two_actual_of_row_match hrow
  rw [hinitial,first_nine_hundred_thirty_six_actual_joined.1] at hstate hm
  refine ⟨?_,fun k hk => ?_⟩
  · rw [hstate,Matrix.mulVec_mulVec,← pow_add]
  · rw [hm k hk,hobs,moments,moments,Matrix.mulVec_mulVec,← pow_add]

def observed968 (k : ℕ) : ZMod 1009 :=
  if k < 936 then observed936 k else G29Temporal32At936_01L.observed32 (k-936)

theorem first_nine_hundred_sixty_eight_actual_joined :
    G29Temporal32At936_01L.at968Last = (exactScaled^968).mulVec actualInitial ∧
      ∀ k<968, observed968 k = moments exactScaled actualObserver actualInitial k := by
  refine ⟨next_thirty_two_actual_joined_at936.1, fun k hk => ?_⟩
  by_cases h : k < 936
  · simpa only [observed968, if_pos h] using first_nine_hundred_thirty_six_actual_joined.2 k h
  · simp only [observed968, if_neg h]
    have hm := next_thirty_two_actual_joined_at936.2 (k-936) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 936 ≤ k)] at hm

#print axioms first_nine_hundred_sixty_eight_actual_joined
end
end RectangularH3.Krylov.TemporalCompact01L
