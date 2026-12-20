import G29Small01Words0Receipt1
import G29Small01Words0Receipt2
import G29Small01Words0Receipt3
import G29Small01Words0Receipt4
import G29Small01Words0Receipt5
import G29Small01Words0Receipt6
import G29Small01Words0Receipt7
import G29Small01Words0Receipt8
import G29Small01Words0Receipt9
import G29Small01Words0Receipt10
import G29Small01Words0Receipt11
import G29Small01Words0Receipt12
import G29Small01Words0Receipt13
import G29Small01Words0Receipt14
import G29Small01Words0Receipt15
import G29Small01Words0Receipt16
namespace RectangularH3.External.G29.Small01.Bank0
open scoped BigOperators
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 9000000
theorem wordAll_from_archive (hFirst : checkWordRange 0 64=true) (i : Fin remain) :
    (sortedNZ i).length≤16 ∧ packedActual i=expectedPacked i := by
  by_cases h0 : i.val < 64
  · exact wordRange _ _ hFirst i (by omega) h0
  by_cases h1 : i.val < 128
  · exact wordRange _ _ wordReceipt1 i (by omega) h1
  by_cases h2 : i.val < 192
  · exact wordRange _ _ wordReceipt2 i (by omega) h2
  by_cases h3 : i.val < 256
  · exact wordRange _ _ wordReceipt3 i (by omega) h3
  by_cases h4 : i.val < 320
  · exact wordRange _ _ wordReceipt4 i (by omega) h4
  by_cases h5 : i.val < 384
  · exact wordRange _ _ wordReceipt5 i (by omega) h5
  by_cases h6 : i.val < 448
  · exact wordRange _ _ wordReceipt6 i (by omega) h6
  by_cases h7 : i.val < 512
  · exact wordRange _ _ wordReceipt7 i (by omega) h7
  by_cases h8 : i.val < 576
  · exact wordRange _ _ wordReceipt8 i (by omega) h8
  by_cases h9 : i.val < 640
  · exact wordRange _ _ wordReceipt9 i (by omega) h9
  by_cases h10 : i.val < 704
  · exact wordRange _ _ wordReceipt10 i (by omega) h10
  by_cases h11 : i.val < 768
  · exact wordRange _ _ wordReceipt11 i (by omega) h11
  by_cases h12 : i.val < 832
  · exact wordRange _ _ wordReceipt12 i (by omega) h12
  by_cases h13 : i.val < 896
  · exact wordRange _ _ wordReceipt13 i (by omega) h13
  by_cases h14 : i.val < 960
  · exact wordRange _ _ wordReceipt14 i (by omega) h14
  by_cases h15 : i.val < 1024
  · exact wordRange _ _ wordReceipt15 i (by omega) h15
  exact wordRange _ _ wordReceipt16 i (by omega) i.isLt

theorem expected_word_actual_mass_from_archive (hFirst : checkWordRange 0 64=true) (f : Nat → Nat) (i : Fin remain) :
    RectangularH3.Krylov.rowMass22 f 16 (expectedPacked i) =
      ∑ j, exactScaledNat i j * f j.val := by
  rw [← (wordAll_from_archive hFirst i).2]
  exact actual_mass _ _ (wordAll_from_archive hFirst i).1
#print axioms expected_word_actual_mass_from_archive
theorem temporal_action_match_from_archive (hFirst : checkWordRange 0 64=true) (i : Fin remain) :
    RectangularH3.Krylov.TemporalCompact01L.rowMass 16 (RectangularH3.Krylov.TemporalCompact01L.getRow i.val) =
      ∑ j, exactScaledNat i j * RectangularH3.Krylov.TemporalCompact01L.X j.val := by
  change RectangularH3.Krylov.rowMass22 RectangularH3.Krylov.TemporalCompact01L.X 16 (expectedPacked i) = _
  exact expected_word_actual_mass_from_archive hFirst _ _
#print axioms temporal_action_match_from_archive
end
end RectangularH3.External.G29.Small01.Bank0
