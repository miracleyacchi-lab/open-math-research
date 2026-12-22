import FastGF2Data9_9_19Slice0
import FastGF2Data9_9_19Slice1
import FastGF2Data9_9_19Slice2
import FastGF2Data9_9_19Slice3
import FastGF2Data9_9_19Slice4
import FastGF2Data9_9_19Slice5
import FastGF2Data9_9_19Slice6
import FastGF2Data9_9_19Slice7
import FastGF2Data9_9_19Slice8
namespace RectangularH3.FastBinary
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 64000000
theorem F9_9_19_verified : check F9_9_19 9 9 19 44 = true := check_of_slices (slice_step (slice_step (slice_step (slice_step (slice_step (slice_step (slice_step (slice_step (slice_step slice_zero F9_9_19_actual_slice0) F9_9_19_actual_slice1) F9_9_19_actual_slice2) F9_9_19_actual_slice3) F9_9_19_actual_slice4) F9_9_19_actual_slice5) F9_9_19_actual_slice6) F9_9_19_actual_slice7) F9_9_19_actual_slice8)
end RectangularH3.FastBinary
