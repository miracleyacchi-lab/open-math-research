import NearPairedCases192
import SplitPilotGrid185
import PairedOrdinaryGrid188
import PairedCatalogGrid191

namespace RectangularH3.SmallWide.Caps148

theorem paired_complete_chunk0_192 : NearChunk192 pairedChunk0192 := by
  change NearChunk192 [(15,66,118), (16,71,131), (17,76,147)]
  apply NearChunk192.cons RectangularH3.SmallWide.Split185.gridSpan_paired_pilot
  apply NearChunk192.cons RectangularH3.SmallWide.Paired186.Ordinary.ordinary_format_grid_expected
  apply NearChunk192.cons RectangularH3.SmallWide.Paired186.InputA17B76C147.pilot1776147_grid
  exact NearChunk192.nil

#print axioms paired_complete_chunk0_192
end RectangularH3.SmallWide.Caps148
