import ShortPaper679Block0161520
import ShortPaper679Block0801520
import ShortPaper679Block1441520
import ShortPaper679Block2081520
import ShortPaper679Block2721520
import ShortPaper679Block3361520
import ShortPaper679Block4001520
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem paper679_all_Rows (u : Fin 378) : checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 u = true := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) trialRows679 h0
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h1:u.val<80
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (16+j)) paper679_Rows16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h2:u.val<144
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (80+j)) paper679_Rows80 (i:=u.val-80) (by omega)
    rw [Nat.add_sub_of_le (by omega : 80≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h3:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (144+j)) paper679_Rows144 (i:=u.val-144) (by omega)
    rw [Nat.add_sub_of_le (by omega : 144≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h4:u.val<272
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (208+j)) paper679_Rows208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h5:u.val<336
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (272+j)) paper679_Rows272 (i:=u.val-272) (by omega)
    rw [Nat.add_sub_of_le (by omega : 272≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<378 then checkRow127 6 7 9 19 Xd679 Yd679 Zd679 W679 Q679 ⟨u,h⟩ else false) (336+j)) paper679_Rows336 (i:=u.val-336) (by omega)
  rw [Nat.add_sub_of_le (by omega : 336≤u.val)] at h
  simp only [dif_pos u.isLt] at h
  exact h
theorem paper679_all_W (u : Fin 418) : goodWord 378 127 (W679.at u) := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun u=>decide (goodWord 378 127 (W679.at u))) trialW679 h0
    exact of_decide_eq_true h
  by_cases h1:u.val<80
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (16+j)) paper679_W16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h2:u.val<144
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (80+j)) paper679_W80 (i:=u.val-80) (by omega)
    rw [Nat.add_sub_of_le (by omega : 80≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h3:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (144+j)) paper679_W144 (i:=u.val-144) (by omega)
    rw [Nat.add_sub_of_le (by omega : 144≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h4:u.val<272
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (208+j)) paper679_W208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h5:u.val<336
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (272+j)) paper679_W272 (i:=u.val-272) (by omega)
    rw [Nat.add_sub_of_le (by omega : 272≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h6:u.val<400
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (336+j)) paper679_W336 (i:=u.val-336) (by omega)
    rw [Nat.add_sub_of_le (by omega : 336≤u.val)] at h
    exact of_decide_eq_true h
  have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 127 (W679.at u))) (400+j)) paper679_W400 (i:=u.val-400) (by omega)
  rw [Nat.add_sub_of_le (by omega : 400≤u.val)] at h
  exact of_decide_eq_true h
theorem paper679_all_Q (u : Fin 378) : goodWord 378 8191 (Q679.at u) := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun u=>decide (goodWord 378 8191 (Q679.at u))) trialQ679 h0
    exact of_decide_eq_true h
  by_cases h1:u.val<80
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (16+j)) paper679_Q16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h2:u.val<144
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (80+j)) paper679_Q80 (i:=u.val-80) (by omega)
    rw [Nat.add_sub_of_le (by omega : 80≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h3:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (144+j)) paper679_Q144 (i:=u.val-144) (by omega)
    rw [Nat.add_sub_of_le (by omega : 144≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h4:u.val<272
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (208+j)) paper679_Q208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h5:u.val<336
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (272+j)) paper679_Q272 (i:=u.val-272) (by omega)
    rw [Nat.add_sub_of_le (by omega : 272≤u.val)] at h
    exact of_decide_eq_true h
  have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 378 8191 (Q679.at u))) (336+j)) paper679_Q336 (i:=u.val-336) (by omega)
  rw [Nat.add_sub_of_le (by omega : 336≤u.val)] at h
  exact of_decide_eq_true h
theorem grid_6_7_9_paper1520 : GridSpan 6 7 9 19 :=
  grid_of_sparse127 (by decide) (by decide) Xd679 Yd679 Zd679 W679 Q679
    paper679_all_W paper679_all_Q paper679_all_Rows
#print axioms grid_6_7_9_paper1520
end RectangularH3.ShortPaper1520
