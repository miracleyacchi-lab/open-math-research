import G29Temporal01LActual552Joined
import G29LocalStates552_1248

namespace RectangularH3.Krylov.TemporalCompact01L
open RectangularH3.External.G29.Small01.Bank0 Matrix
open scoped Matrix
noncomputable section
set_option maxRecDepth 16000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem chrono552 :
    G29Temporal32At520_01L.lastTape = G29Temporal32At552_01L.firstTape ∧
    rowTape = G29Temporal32At552_01L.rowTape ∧ obsTape = G29Temporal32At552_01L.obsTape := ⟨rfl, rfl, rfl⟩

theorem physical_states552_1248 :
    ∀ k ≤ 32, (fun j : Fin remain =>
        (digit G29Temporal32At552_01L.B (G29Temporal32At552_01L.getState j.val) k : ZMod 1009)) =
      (exactScaled^(552+k)).mulVec actualInitial := by
  have hrow (i : Fin remain) :
      G29Temporal32At552_01L.rowMass 16 (G29Temporal32At552_01L.getRow i.val) =
        ∑ j, exactScaledNat i j * G29Temporal32At552_01L.X j.val := by
    have h := expected_word_actual_mass G29Temporal32At552_01L.X i
    change rowMass22 G29Temporal32At552_01L.X 16
      (G29Temporal32At552_01L.getRow i.val) = _ 
    rw [show G29Temporal32At552_01L.getRow i.val = expectedPacked i by
      unfold G29Temporal32At552_01L.getRow expectedPacked getRow
        G29Temporal32At552_01L.readTape readTape
      rw [← chrono552.2.1]]
    exact h
  have hinitial : G29Temporal32At552_01L.localInitial1248 = G29Temporal32At520_01L.at552Last := by
    funext i
    unfold G29Temporal32At552_01L.localInitial1248 G29Temporal32At520_01L.at552Last G29Temporal32At552_01L.getFirst G29Temporal32At520_01L.getLast
      G29Temporal32At552_01L.readTape G29Temporal32At520_01L.readTape
    rw [chrono552.1]
  intro k hk
  rw [G29Temporal32At552_01L.local_states552_of_row_match1248 hrow k hk, hinitial,
    first_five_hundred_fifty_two_actual_joined.1, Matrix.mulVec_mulVec, ← pow_add]
  rw [Nat.add_comm]

#print axioms physical_states552_1248
end
end RectangularH3.Krylov.TemporalCompact01L
