import GF5ShardF42566ActualRad0134
import GF5ShardF42566Config
import Packed5FactoredSound
import GF5ShardF42566C38Part5v0113
import GF5ShardF42566C38Part6v0113
import GF5ShardF42566C38Part7v0113
import GF5ShardF42566C38Part8v0113
import GF5ShardF42566C38Part9v0113
import GF5ShardF42566C38Part10v0113
import GF5ShardF42566C38Part11v0113
import GF5ShardF42566C38Part12v0113
import GF5ShardF42566C38Part13v0113


namespace RectangularH3.Packed5.GF5ShardF42566
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000

theorem link_don : matrix don 132 145 = GF5.donor (a := 4) (b := 25) (matrix z 5 66)
    (fun k => matrix (.window hAll (k.val*2)) 2 29)
    (fun t => matrix (.window gAll (t.val*29)) 29 29) finSumFinEquiv := by
  apply donor_eq (Z := z) (H := hAll) (G := gAll) (M := don) (a := 4) (b := 25) (c := 66) (d := 5) (e := 29)
  intro ii jj
  have hi := ii.isLt
  by_cases h0 : ii.val < 16
  · exact checkedRel don__0 (by omega) h0 jj.isLt
  by_cases h16 : ii.val < 32
  · exact checkedRel don__16 (by omega) h16 jj.isLt
  by_cases h32 : ii.val < 48
  · exact checkedRel don__32 (by omega) h32 jj.isLt
  by_cases h48 : ii.val < 64
  · exact checkedRel don__48 (by omega) h48 jj.isLt
  by_cases h64 : ii.val < 80
  · exact checkedRel don__64 (by omega) h64 jj.isLt
  by_cases h80 : ii.val < 96
  · exact checkedRel don__80 (by omega) h80 jj.isLt
  by_cases h96 : ii.val < 112
  · exact checkedRel don__96 (by omega) h96 jj.isLt
  by_cases h112 : ii.val < 128
  · exact checkedRel don__112 (by omega) h112 jj.isLt
  exact checkedRel don__128 (by omega) (by omega) jj.isLt


theorem check_hDonor : D.Donor = GF5.donor (a := 4) (b := 25) D.Z D.H D.G D.tag := link_don


#print axioms check_hDonor
end RectangularH3.Packed5.GF5ShardF42566
