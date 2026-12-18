import NearPairedCases192
import PairedDualInputs193
import PairedCatalogGridA16B78C139
import PairedCatalogGridA16B81C145
import PairedCatalogGridA18B66C134
import PairedCatalogGridA18B69C149
import PairedCatalogGridA18B103C187

namespace RectangularH3.SmallWide.Caps148

theorem pairedExactChunk1193 (dual : PairedDualInputs193) : NearChunk192 pairedChunk1192 := by
  refine NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.cons ?_ (NearChunk192.nil))))))
  · change NearKey192.goal (16,78,139)
    exact RectangularH3.SmallWide.Paired186.InputA16B78C139.pilot1678139_grid
  · change NearKey192.goal (16,81,145)
    exact RectangularH3.SmallWide.Paired186.InputA16B81C145.pilot1681145_grid
  · change NearKey192.goal (17,71,128)
    exact dual.d17_71_128
  · change NearKey192.goal (18,66,134)
    exact RectangularH3.SmallWide.Paired186.InputA18B66C134.pilot1866134_grid
  · change NearKey192.goal (18,69,149)
    exact RectangularH3.SmallWide.Paired186.InputA18B69C149.pilot1869149_grid
  · change NearKey192.goal (18,103,187)
    exact RectangularH3.SmallWide.Paired186.InputA18B103C187.pilot18103187_grid

#print axioms pairedExactChunk1193

end RectangularH3.SmallWide.Caps148
