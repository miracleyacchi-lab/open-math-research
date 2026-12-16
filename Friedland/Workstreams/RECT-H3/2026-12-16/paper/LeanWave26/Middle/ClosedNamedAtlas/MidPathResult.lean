import MidPathGrid
import MidFanCarry
import MidPathData14_19_36
import MidPathData15_15_33
import MidPathData17_17_37
import MidPathData17_17_38
import MidPathData18_18_43
import MidPathData18_25_46
import MidPathData19_21_43
import MidPathData20_22_45
import MidPathData21_21_46
import MidPathData22_23_48
import MidPathData23_23_51
import MidPathData23_27_53

/-! All twelve remaining named cases from the Wave25C medium-lower
roster, and hence the entire original 200-key roster.  This is not the
entire smallLower branch. -/
namespace RectangularH3.Packet.Path
open SplitClip
set_option maxHeartbeats 10000000
set_option maxRecDepth 9000


theorem grid_14_19_36 : GridSpan 14 19 36 (expected 14 19 36) := by
  have h := grid (by decide) (by decide) valid_14_19_36
  exact h
#print axioms grid_14_19_36


theorem grid_15_15_33 : GridSpan 15 15 33 (expected 15 15 33) := by
  have h := grid (by decide) (by decide) valid_15_15_33
  exact h
#print axioms grid_15_15_33


theorem grid_17_17_37 : GridSpan 17 17 37 (expected 17 17 37) := by
  have h := grid (by decide) (by decide) valid_17_17_37
  exact h
#print axioms grid_17_17_37


theorem grid_17_17_38 : GridSpan 17 17 38 (expected 17 17 38) := by
  have h := grid (by decide) (by decide) valid_17_17_38
  exact h
#print axioms grid_17_17_38


theorem grid_18_18_43 : GridSpan 18 18 43 (expected 18 18 43) := by
  have h := grid (by decide) (by decide) valid_18_18_43
  exact h
#print axioms grid_18_18_43


theorem grid_18_25_46 : GridSpan 18 25 46 (expected 18 25 46) := by
  have h := grid (by decide) (by decide) valid_18_25_46
  exact h
#print axioms grid_18_25_46


theorem grid_19_21_43 : GridSpan 19 21 43 (expected 19 21 43) := by
  have h := grid (by decide) (by decide) valid_19_21_43
  exact h
#print axioms grid_19_21_43


theorem grid_20_22_45 : GridSpan 20 22 45 (expected 20 22 45) := by
  have h := grid (by decide) (by decide) valid_20_22_45
  exact h
#print axioms grid_20_22_45


theorem grid_21_21_46 : GridSpan 21 21 46 (expected 21 21 46) := by
  have h := grid (by decide) (by decide) valid_21_21_46
  exact h
#print axioms grid_21_21_46


theorem grid_22_23_48 : GridSpan 22 23 48 (expected 22 23 48) := by
  have h := grid (by decide) (by decide) valid_22_23_48
  exact h
#print axioms grid_22_23_48


theorem grid_23_23_51 : GridSpan 23 23 51 (expected 23 23 51) := by
  have h := grid (by decide) (by decide) valid_23_23_51
  exact h
#print axioms grid_23_23_51


theorem grid_23_27_53 : GridSpan 23 27 53 (expected 23 27 53) := by
  have h := grid (by decide) (by decide) valid_23_27_53
  exact h
#print axioms grid_23_27_53

theorem close25c : GridOn Fan.remaining25c := by
  intro a b c h
  simp only [Fan.remaining25c,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact grid_14_19_36
  · exact grid_15_15_33
  · exact grid_17_17_37
  · exact grid_17_17_38
  · exact grid_18_18_43
  · exact grid_18_25_46
  · exact grid_19_21_43
  · exact grid_20_22_45
  · exact grid_21_21_46
  · exact grid_22_23_48
  · exact grid_23_23_51
  · exact grid_23_27_53

theorem prior_covered : GridOn prior :=
  Fan.remaining_iff25c.mpr close25c

theorem counts26 : Fan.remaining25c.length = 12 ∧ prior.length = 200 := by decide +kernel

#print axioms close25c
#print axioms prior_covered
#print axioms counts26
end RectangularH3.Packet.Path
