import GF5ShardF42566VQR
import GF5ShardF42566VG
import GF5ShardF42566VHG
import GF5ShardF42566VHS
import GF5ShardF42566VOwn
namespace RectangularH3.Packed5.GF5ShardF42566
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

theorem valid : GF5.Valid D where
  hG := check_hG
  hQR := check_hQR
  hQS := check_hQS
  hRad := check_hRad
  hHG := check_hHG
  hHS := check_hHS
  hOwn := check_hOwn
  hDonor := check_hDonor
  hD := check_hD

theorem exact_grid : GridSpan 4 25 66 (expected 4 25 66) :=
  GF5.grid_of_factored5 D valid (by decide)

#print axioms valid
#print axioms exact_grid

end RectangularH3.Packed5.GF5ShardF42566
