import Partial62021Block0001630
import Partial62021Block0161630
import Partial62021Block0641630
import Partial62021Block1121630
import Partial62021Block1601630
import Partial62021Block2081630
import Partial62021Block2561630
import Partial62021Block3041630
import Partial62021Block3521630
namespace RectangularH3.ShortPaper1630
open Packed5 RectangularH3.ShortPaper1520
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
theorem paper62021_all_Rows (u : Fin 360) : checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 u=true := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (0+j)) paper62021_Rows0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (16+j)) paper62021_Rows16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (64+j)) paper62021_Rows64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (112+j)) paper62021_Rows112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (160+j)) paper62021_Rows160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (208+j)) paper62021_Rows208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (256+j)) paper62021_Rows256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (304+j)) paper62021_Rows304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartRow 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021 ⟨u,h⟩ else false) (352+j)) paper62021_Rows352 (i:=u.val-352) (by omega)
  rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
  simp only [dif_pos u.isLt] at h
  exact h
theorem paper62021_all_Coeff (u : Fin 360) : checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 u=true := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (0+j)) paper62021_Coeff0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (16+j)) paper62021_Coeff16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (64+j)) paper62021_Coeff64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (112+j)) paper62021_Coeff112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (160+j)) paper62021_Coeff160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (208+j)) paper62021_Coeff208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (256+j)) paper62021_Coeff256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (304+j)) paper62021_Coeff304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    simp only [dif_pos u.isLt] at h
    exact h
  have h:=verifyRange_at (P:=fun j=>(fun u=>if h:u<360 then checkPartCoeff 6 20 3 56 8 firstEight1630 X62021 Y62021 Z62021 ⟨u,h⟩ else false) (352+j)) paper62021_Coeff352 (i:=u.val-352) (by omega)
  rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
  simp only [dif_pos u.isLt] at h
  exact h
theorem paper62021_all_W (u : Fin 376) : goodWord 360 127 (W62021.at u) := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (0+j)) paper62021_W0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    exact of_decide_eq_true h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (16+j)) paper62021_W16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (64+j)) paper62021_W64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (112+j)) paper62021_W112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (160+j)) paper62021_W160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (208+j)) paper62021_W208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (256+j)) paper62021_W256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (304+j)) paper62021_W304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    exact of_decide_eq_true h
  have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 127 (W62021.at u))) (352+j)) paper62021_W352 (i:=u.val-352) (by omega)
  rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
  exact of_decide_eq_true h
theorem paper62021_all_Q (u : Fin 360) : goodWord 360 8191 (Q62021.at u) := by
  have hu:=u.isLt
  by_cases h0:u.val<16
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (0+j)) paper62021_Q0 (i:=u.val) (by omega)
    simp only [Nat.zero_add] at h
    exact of_decide_eq_true h
  by_cases h1:u.val<64
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (16+j)) paper62021_Q16 (i:=u.val-16) (by omega)
    rw [Nat.add_sub_of_le (by omega : 16≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h2:u.val<112
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (64+j)) paper62021_Q64 (i:=u.val-64) (by omega)
    rw [Nat.add_sub_of_le (by omega : 64≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h3:u.val<160
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (112+j)) paper62021_Q112 (i:=u.val-112) (by omega)
    rw [Nat.add_sub_of_le (by omega : 112≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h4:u.val<208
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (160+j)) paper62021_Q160 (i:=u.val-160) (by omega)
    rw [Nat.add_sub_of_le (by omega : 160≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h5:u.val<256
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (208+j)) paper62021_Q208 (i:=u.val-208) (by omega)
    rw [Nat.add_sub_of_le (by omega : 208≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h6:u.val<304
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (256+j)) paper62021_Q256 (i:=u.val-256) (by omega)
    rw [Nat.add_sub_of_le (by omega : 256≤u.val)] at h
    exact of_decide_eq_true h
  by_cases h7:u.val<352
  · have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (304+j)) paper62021_Q304 (i:=u.val-304) (by omega)
    rw [Nat.add_sub_of_le (by omega : 304≤u.val)] at h
    exact of_decide_eq_true h
  have h:=verifyRange_at (P:=fun j=>(fun u=>decide (goodWord 360 8191 (Q62021.at u))) (352+j)) paper62021_Q352 (i:=u.val-352) (by omega)
  rw [Nat.add_sub_of_le (by omega : 352≤u.val)] at h
  exact of_decide_eq_true h
theorem grid_6_20_21_paper1630 : GridSpan 6 20 21 56 :=
  grid_62021_of_one_partial1630 (fun u k => (factor127 Z62021 u k : ℂ))
    (partial_surj_of_packed127_1630 firstEight1630 X62021 Y62021 Z62021 W62021 Q62021
      paper62021_all_W paper62021_all_Q paper62021_all_Coeff paper62021_all_Rows)

#print axioms grid_6_20_21_paper1630
end RectangularH3.ShortPaper1630
