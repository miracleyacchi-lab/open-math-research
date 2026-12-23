import ShortPaper6811Block0001550
import ShortPaper6811Block0161550
import ShortPaper6811Block0641550
import ShortPaper6811Block1121550
import ShortPaper6811Block1601550
import ShortPaper6811Block2081550
import ShortPaper6811Block2561550
import ShortPaper6811Block3041550
import ShortPaper6811Block3521550
import ShortPaper6811Block4001550
import ShortPaper6811Block4481550
import ShortPaper6811Block4961550
import ShortPaper6811Block5441550
namespace RectangularH3.ShortPaper1520
open Packed5
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
theorem paper6811_all_Rows (u : Fin 528) : checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 u = true := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (0+j)) paper6811_Rows0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (16+j)) paper6811_Rows16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (64+j)) paper6811_Rows64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (112+j)) paper6811_Rows112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (160+j)) paper6811_Rows160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (208+j)) paper6811_Rows208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (256+j)) paper6811_Rows256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (304+j)) paper6811_Rows304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h8:u.val<400
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (352+j)) paper6811_Rows352 (i:=u.val-352) (by omega)
    rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h9:u.val<448
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (400+j)) paper6811_Rows400 (i:=u.val-400) (by omega)
    rw [Nat.add_sub_of_le (by omega : 400≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h10:u.val<496
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (448+j)) paper6811_Rows448 (i:=u.val-448) (by omega)
    rw [Nat.add_sub_of_le (by omega : 448≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkRow127 6 8 11 23 Xd6811 Yd6811 Zd6811 W6811 Q6811 ⟨u,h⟩ else false) (496+j)) paper6811_Rows496 (i:=u.val-496) (by omega)
  rw [Nat.add_sub_of_le (by omega : 496≤u.val)] at h
  simp only [dif_pos u.isLt] at h
  exact h
theorem paper6811_all_Coeff (u : Fin 528) : checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 u=true := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (0+j)) paper6811_Coeff0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (16+j)) paper6811_Coeff16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (64+j)) paper6811_Coeff64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (112+j)) paper6811_Coeff112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (160+j)) paper6811_Coeff160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (208+j)) paper6811_Coeff208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (256+j)) paper6811_Coeff256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (304+j)) paper6811_Coeff304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h8:u.val<400
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (352+j)) paper6811_Coeff352 (i:=u.val-352) (by omega)
    rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h9:u.val<448
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (400+j)) paper6811_Coeff400 (i:=u.val-400) (by omega)
    rw [Nat.add_sub_of_le (by omega : 400≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h10:u.val<496
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (448+j)) paper6811_Coeff448 (i:=u.val-448) (by omega)
    rw [Nat.add_sub_of_le (by omega : 448≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<528 then checkCoeff127 6 8 11 23 Xd6811 Yd6811 Zd6811 ⟨u,h⟩ else false) (496+j)) paper6811_Coeff496 (i:=u.val-496) (by omega)
  rw [Nat.add_sub_of_le (by omega : 496≤u.val)] at h
  simp only [dif_pos u.isLt] at h
  exact h
theorem paper6811_all_W (u : Fin 575) : goodWord 528 127 (W6811.at u) := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (0+j)) paper6811_W0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    exact of_decide_eq_true h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (16+j)) paper6811_W16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (64+j)) paper6811_W64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (112+j)) paper6811_W112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (160+j)) paper6811_W160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (208+j)) paper6811_W208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (256+j)) paper6811_W256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (304+j)) paper6811_W304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h8:u.val<400
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (352+j)) paper6811_W352 (i:=u.val-352) (by omega)
    rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h9:u.val<448
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (400+j)) paper6811_W400 (i:=u.val-400) (by omega)
    rw [Nat.add_sub_of_le (by omega : 400≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h10:u.val<496
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (448+j)) paper6811_W448 (i:=u.val-448) (by omega)
    rw [Nat.add_sub_of_le (by omega : 448≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h11:u.val<544
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (496+j)) paper6811_W496 (i:=u.val-496) (by omega)
    rw [Nat.add_sub_of_le (by omega : 496≤u.val)] at h
    exact of_decide_eq_true h
  have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 127 (W6811.at u))) (544+j)) paper6811_W544 (i:=u.val-544) (by omega)
  rw [Nat.add_sub_of_le (by omega : 544≤u.val)] at h
  exact of_decide_eq_true h
theorem paper6811_all_Q (u : Fin 528) : goodWord 528 8191 (Q6811.at u) := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (0+j)) paper6811_Q0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    exact of_decide_eq_true h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (16+j)) paper6811_Q16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (64+j)) paper6811_Q64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (112+j)) paper6811_Q112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (160+j)) paper6811_Q160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (208+j)) paper6811_Q208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (256+j)) paper6811_Q256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (304+j)) paper6811_Q304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h8:u.val<400
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (352+j)) paper6811_Q352 (i:=u.val-352) (by omega)
    rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h9:u.val<448
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (400+j)) paper6811_Q400 (i:=u.val-400) (by omega)
    rw [Nat.add_sub_of_le (by omega : 400≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h10:u.val<496
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (448+j)) paper6811_Q448 (i:=u.val-448) (by omega)
    rw [Nat.add_sub_of_le (by omega : 448≤u.val)] at h
    exact of_decide_eq_true h
  have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 528 8191 (Q6811.at u))) (496+j)) paper6811_Q496 (i:=u.val-496) (by omega)
  rw [Nat.add_sub_of_le (by omega : 496≤u.val)] at h
  exact of_decide_eq_true h
theorem grid_6_8_11_paper1550 : GridSpan 6 8 11 23 :=
  grid_of_sparse127_actual (by decide) Xd6811 Yd6811 Zd6811 W6811 Q6811
    paper6811_all_W paper6811_all_Q paper6811_all_Coeff paper6811_all_Rows
#print axioms grid_6_8_11_paper1550
end RectangularH3.ShortPaper1520
