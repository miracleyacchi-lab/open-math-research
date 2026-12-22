import GF5ShardF42566VQR
import GF5ShardF42566VG
import GF5ShardF42566VHG
import GF5ShardF42566VHS
import GF5ShardF42566VOwn

namespace RectangularH3.Packed5.GF5ShardF42566

theorem valid_compact1741 : GF5.Valid D where
  hG := check_hG
  hQR := check_hQR
  hQS := check_hQS
  hRad := check_hRad
  hHG := check_hHG
  hHS := check_hHS
  hOwn := check_hOwn
  hDonor := check_hDonor
  hD := check_hD

theorem exact_grid_compact1741 : GridSpan 4 25 66 (expected 4 25 66) :=
  GF5.grid_of_factored5 D valid_compact1741 (by decide)

end RectangularH3.Packed5.GF5ShardF42566
