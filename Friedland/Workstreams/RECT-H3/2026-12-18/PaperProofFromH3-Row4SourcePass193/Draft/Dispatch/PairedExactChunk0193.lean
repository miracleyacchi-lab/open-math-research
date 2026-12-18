import NearPairedCases192
import SplitPilotGrid185
import PairedOrdinaryGrid188
import PairedCatalogGrid191

namespace RectangularH3.SmallWide.Caps148

theorem pairedExactChunk0193 : NearChunk192 pairedChunk0192 := by
  refine NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.nil)))
  · change NearKey192.goal (15,66,118)
    exact RectangularH3.SmallWide.Split185.gridSpan_paired_pilot
  · change NearKey192.goal (16,71,131)
    exact RectangularH3.SmallWide.Paired186.Ordinary.ordinary_format_grid_expected
  · change NearKey192.goal (17,76,147)
    exact RectangularH3.SmallWide.Paired186.InputA17B76C147.pilot1776147_grid

#print axioms pairedExactChunk0193

end RectangularH3.SmallWide.Caps148
