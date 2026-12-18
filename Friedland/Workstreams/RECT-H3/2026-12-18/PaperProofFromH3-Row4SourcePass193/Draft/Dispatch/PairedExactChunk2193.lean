import NearPairedCases192
import PairedDualInputs193
import PairedCatalogGridA19B67C124
import PairedCatalogGridA19B68C127
import PairedCatalogGridA19B70C130
import PairedCatalogGridA19B71C127

namespace RectangularH3.SmallWide.Caps148

theorem pairedExactChunk2193 (dual : PairedDualInputs193) : NearChunk192 pairedChunk2192 := by
  refine NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.nil))))))
  · change NearKey192.goal (19,67,124)
    exact RectangularH3.SmallWide.Paired186.InputA19B67C124.pilot1967124_grid
  · change NearKey192.goal (19,68,127)
    exact RectangularH3.SmallWide.Paired186.InputA19B68C127.pilot1968127_grid
  · change NearKey192.goal (19,70,130)
    exact RectangularH3.SmallWide.Paired186.InputA19B70C130.pilot1970130_grid
  · change NearKey192.goal (19,71,127)
    exact RectangularH3.SmallWide.Paired186.InputA19B71C127.pilot1971127_grid
  · change NearKey192.goal (19,72,128)
    exact dual.d19_72_128
  · change NearKey192.goal (19,75,136)
    exact dual.d19_75_136

#print axioms pairedExactChunk2193

end RectangularH3.SmallWide.Caps148
