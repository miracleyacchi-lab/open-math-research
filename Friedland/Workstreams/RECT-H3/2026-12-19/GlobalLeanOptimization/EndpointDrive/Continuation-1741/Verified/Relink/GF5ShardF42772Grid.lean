import GF5ShardF42772ActualInverses0330
import GF5ShardF42772ActualRadialPair0330
import GF5ShardF42772ActualDonor0330
import GF5ShardF42772VG
import GF5ShardF42772VHG
import GF5ShardF42772VHS
import GF5ShardF42772VOwn
namespace RectangularH3.Packed5.GF5ShardF42772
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

theorem exact_grid : GridSpan 4 27 72 (expected 4 27 72) :=
  GF5.grid_of_factored5 D valid (by decide)

theorem expected_4_27_72_eq_77_0412 : expected 4 27 72 = 77 := by decide

theorem exact_grid_77_0412 : GridSpan 4 27 72 77 := by
  rw [← expected_4_27_72_eq_77_0412]
  exact exact_grid

#print axioms valid
#print axioms exact_grid

end RectangularH3.Packed5.GF5ShardF42772
