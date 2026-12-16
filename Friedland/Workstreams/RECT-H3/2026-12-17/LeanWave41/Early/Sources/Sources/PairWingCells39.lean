import PairWingGridsA39
import PairWingGridsB39
import PairWingGridsC39
import PairWingGridsD39
import Early30Point

namespace RectangularH3.Middle29.Early
open Split26.Pair39

private theorem restore_cell {a b c : ℕ} {tail : List (ℕ × ℕ × ℕ)}
    (h : GridSpan a b c (expected a b c))
    (g : ∀ i j k, (i,j,k) ∈ tail → GridSpan i j k (expected i j k)) :
    ∀ i j k, (i,j,k) ∈ (a,b,c) :: tail → GridSpan i j k (expected i j k) := by
  intro i j k hm
  rcases List.mem_cons.mp hm with he|hm
  · obtain ⟨rfl,hrest⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hrest
    exact h
  · exact g i j k hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_remaining_paired39 : Remaining := by
  unfold Remaining outstanding
  refine restore_cell (a:=13) (b:=18) (c:=30) WingD.cell_13_18_30 ?_
  refine restore_cell (a:=13) (b:=24) (c:=26) WingA.cell_13_24_26 ?_
  refine restore_cell (a:=14) (b:=15) (c:=25) WingA.cell_14_15_25 ?_
  refine restore_cell (a:=14) (b:=23) (c:=24) WingA.cell_14_23_24 ?_
  refine restore_cell (a:=14) (b:=28) (c:=38) WingA.cell_14_28_38 ?_
  refine restore_cell (a:=14) (b:=29) (c:=35) WingA.cell_14_29_35 ?_
  refine restore_cell (a:=14) (b:=34) (c:=36) WingA.cell_14_34_36 ?_
  refine restore_cell (a:=14) (b:=49) (c:=53) WingA.cell_14_49_53 ?_
  refine restore_cell (a:=14) (b:=55) (c:=61) WingA.cell_14_55_61 ?_
  refine restore_cell (a:=14) (b:=61) (c:=69) WingA.cell_14_61_69 ?_
  refine restore_cell (a:=14) (b:=64) (c:=73) WingA.cell_14_64_73 ?_
  refine restore_cell (a:=15) (b:=26) (c:=28) WingA.cell_15_26_28 ?_
  refine restore_cell (a:=15) (b:=52) (c:=56) WingA.cell_15_52_56 ?_
  refine restore_cell (a:=16) (b:=22) (c:=34) WingA.cell_16_22_34 ?_
  refine restore_cell (a:=16) (b:=27) (c:=29) WingA.cell_16_27_29 ?_
  refine restore_cell (a:=16) (b:=28) (c:=29) WingA.cell_16_28_29 ?_
  refine restore_cell (a:=16) (b:=32) (c:=39) WingA.cell_16_32_39 ?_
  refine restore_cell (a:=16) (b:=41) (c:=54) WingD.cell_16_41_54 ?_
  refine restore_cell (a:=16) (b:=42) (c:=50) WingA.cell_16_42_50 ?_
  refine restore_cell (a:=16) (b:=43) (c:=58) WingA.cell_16_43_58 ?_
  refine restore_cell (a:=16) (b:=45) (c:=48) WingA.cell_16_45_48 ?_
  refine restore_cell (a:=16) (b:=47) (c:=49) WingA.cell_16_47_49 ?_
  refine restore_cell (a:=16) (b:=59) (c:=64) WingA.cell_16_59_64 ?_
  refine restore_cell (a:=17) (b:=21) (c:=35) WingD.cell_17_21_35 ?_
  refine restore_cell (a:=17) (b:=24) (c:=35) WingB.cell_17_24_35 ?_
  refine restore_cell (a:=17) (b:=59) (c:=69) WingB.cell_17_59_69 ?_
  refine restore_cell (a:=18) (b:=19) (c:=29) WingB.cell_18_19_29 ?_
  refine restore_cell (a:=18) (b:=20) (c:=26) WingB.cell_18_20_26 ?_
  refine restore_cell (a:=18) (b:=29) (c:=38) WingB.cell_18_29_38 ?_
  refine restore_cell (a:=18) (b:=35) (c:=38) WingB.cell_18_35_38 ?_
  refine restore_cell (a:=18) (b:=62) (c:=64) WingB.cell_18_62_64 ?_
  refine restore_cell (a:=18) (b:=64) (c:=77) WingB.cell_18_64_77 ?_
  refine restore_cell (a:=19) (b:=20) (c:=29) WingB.cell_19_20_29 ?_
  refine restore_cell (a:=19) (b:=23) (c:=37) WingB.cell_19_23_37 ?_
  refine restore_cell (a:=19) (b:=26) (c:=39) WingB.cell_19_26_39 ?_
  refine restore_cell (a:=19) (b:=30) (c:=42) WingB.cell_19_30_42 ?_
  refine restore_cell (a:=20) (b:=25) (c:=40) WingB.cell_20_25_40 ?_
  refine restore_cell (a:=20) (b:=26) (c:=38) WingB.cell_20_26_38 ?_
  refine restore_cell (a:=20) (b:=33) (c:=46) WingB.cell_20_33_46 ?_
  refine restore_cell (a:=20) (b:=37) (c:=47) WingB.cell_20_37_47 ?_
  refine restore_cell (a:=20) (b:=40) (c:=56) WingB.cell_20_40_56 ?_
  refine restore_cell (a:=20) (b:=41) (c:=42) WingB.cell_20_41_42 ?_
  refine restore_cell (a:=20) (b:=49) (c:=60) WingB.cell_20_49_60 ?_
  refine restore_cell (a:=21) (b:=26) (c:=34) WingC.cell_21_26_34 ?_
  refine restore_cell (a:=21) (b:=28) (c:=35) WingC.cell_21_28_35 ?_
  refine restore_cell (a:=21) (b:=62) (c:=82) WingC.cell_21_62_82 ?_
  refine restore_cell (a:=22) (b:=23) (c:=41) WingC.cell_22_23_41 ?_
  refine restore_cell (a:=22) (b:=26) (c:=37) WingC.cell_22_26_37 ?_
  refine restore_cell (a:=22) (b:=28) (c:=33) WingC.cell_22_28_33 ?_
  refine restore_cell (a:=22) (b:=41) (c:=45) WingC.cell_22_41_45 ?_
  refine restore_cell (a:=22) (b:=43) (c:=55) WingC.cell_22_43_55 ?_
  refine restore_cell (a:=22) (b:=44) (c:=54) WingC.cell_22_44_54 ?_
  refine restore_cell (a:=22) (b:=47) (c:=62) WingC.cell_22_47_62 ?_
  refine restore_cell (a:=22) (b:=51) (c:=69) WingC.cell_22_51_69 ?_
  refine restore_cell (a:=23) (b:=26) (c:=30) WingC.cell_23_26_30 ?_
  refine restore_cell (a:=23) (b:=51) (c:=55) WingC.cell_23_51_55 ?_
  refine restore_cell (a:=23) (b:=51) (c:=61) WingC.cell_23_51_61 ?_
  refine restore_cell (a:=24) (b:=34) (c:=39) WingC.cell_24_34_39 ?_
  refine restore_cell (a:=24) (b:=59) (c:=64) WingC.cell_24_59_64 ?_
  intro _ _ _ h
  cases h

#print axioms all_remaining_paired39
end RectangularH3.Middle29.Early
