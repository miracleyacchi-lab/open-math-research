import ThirdAllocA15B2ArchiveData

namespace RectangularH3.EarlyTransport46
set_option maxHeartbeats 30000000
set_option maxRecDepth 24000

private def allocationsA15B2_split_row0 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (81, 618, [(0,12,41), (1,5,13), (1,7,28), (2,0,16), (2,10,25), (3,8,32), (3,13,9), (4,1,32), (4,2,10), (5,0,8), (5,4,11), (5,9,11), (5,14,11), (6,0,2), (6,2,24), (6,5,12), (6,12,3), (7,0,41), (8,6,32), (8,7,9), (9,11,32), (9,12,10), (10,0,41), (11,0,41), (12,0,41), (13,3,32), (13,7,9), (14,2,19), (14,13,23)])

private theorem allocationsA15B2_split_ok0 : allocReceiptNext 15 (allocationsA15B2_split_row0).1 (allocationsA15B2_split_row0).2.1 (allocationsA15B2_split_row0).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row1 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (82, 625, [(0,7,41), (1,0,36), (1,3,6), (2,10,42), (3,5,7), (3,13,34), (4,6,36), (4,9,6), (5,3,42), (6,4,32), (6,8,9), (7,3,6), (7,12,36), (8,2,4), (8,11,19), (8,14,19), (9,2,15), (9,5,9), (9,7,17), (10,9,30), (10,13,12), (11,0,2), (11,3,7), (11,5,3), (11,6,2), (11,8,10), (11,9,2), (11,10,16), (12,0,41), (13,1,29), (13,4,13), (14,3,40), (14,12,2)])

private theorem allocationsA15B2_split_ok1 : allocReceiptNext 15 (allocationsA15B2_split_row1).1 (allocationsA15B2_split_row1).2.1 (allocationsA15B2_split_row1).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row2 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (83, 633, [(0,12,42), (1,5,12), (1,7,30), (2,0,16), (2,10,26), (3,8,33), (3,13,9), (4,1,33), (4,2,10), (5,0,6), (5,4,12), (5,9,12), (5,14,12), (6,0,4), (6,2,8), (6,5,14), (6,12,16), (7,0,42), (8,6,33), (8,7,9), (9,11,33), (9,12,10), (10,0,42), (11,0,42), (12,0,42), (13,3,33), (13,7,9), (14,2,19), (14,13,24)])

private theorem allocationsA15B2_split_ok2 : allocReceiptNext 15 (allocationsA15B2_split_row2).1 (allocationsA15B2_split_row2).2.1 (allocationsA15B2_split_row2).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row3 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (84, 640, [(0,7,42), (1,0,37), (1,3,6), (2,10,43), (3,5,6), (3,13,36), (4,6,37), (4,9,6), (5,3,43), (6,4,34), (6,8,8), (7,3,6), (7,12,37), (8,2,3), (8,11,20), (8,14,20), (9,2,17), (9,5,7), (9,7,18), (10,9,31), (10,13,12), (11,3,8), (11,5,6), (11,8,12), (11,10,17), (12,0,36), (12,5,2), (12,6,2), (12,9,2), (13,1,30), (13,4,13), (14,4,41), (14,12,2)])

private theorem allocationsA15B2_split_ok3 : allocReceiptNext 15 (allocationsA15B2_split_row3).1 (allocationsA15B2_split_row3).2.1 (allocationsA15B2_split_row3).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row4 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (85, 648, [(0,12,43), (1,5,11), (1,7,32), (2,0,16), (2,10,27), (3,8,34), (3,13,9), (4,1,34), (4,2,10), (5,0,4), (5,4,13), (5,9,13), (5,14,13), (6,0,7), (6,2,15), (6,5,16), (6,12,5), (7,0,43), (8,6,34), (8,7,9), (9,11,34), (9,12,10), (10,7,43), (11,1,43), (12,1,43), (13,3,34), (13,7,9), (14,2,19), (14,13,25)])

private theorem allocationsA15B2_split_ok4 : allocReceiptNext 15 (allocationsA15B2_split_row4).1 (allocationsA15B2_split_row4).2.1 (allocationsA15B2_split_row4).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row5 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (86, 655, [(0,7,43), (1,0,38), (1,3,6), (2,10,44), (3,5,5), (3,13,38), (4,6,38), (4,9,6), (5,3,44), (6,4,36), (6,8,7), (7,3,6), (7,12,38), (8,2,2), (8,11,21), (8,14,21), (9,2,19), (9,5,5), (9,7,19), (10,9,32), (10,13,12), (11,3,2), (11,5,10), (11,8,14), (11,10,18), (12,0,30), (12,3,7), (12,5,2), (12,6,2), (12,9,2), (13,1,31), (13,4,13), (14,6,42), (14,12,2)])

private theorem allocationsA15B2_split_ok5 : allocReceiptNext 15 (allocationsA15B2_split_row5).1 (allocationsA15B2_split_row5).2.1 (allocationsA15B2_split_row5).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row6 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (87, 663, [(0,12,44), (1,5,10), (1,7,34), (2,0,16), (2,10,28), (3,8,35), (3,13,9), (4,1,35), (4,2,10), (5,0,2), (5,4,14), (5,9,14), (5,14,14), (6,0,10), (6,2,12), (6,5,18), (6,12,4), (7,0,42), (7,12,2), (8,6,35), (8,7,9), (9,11,35), (9,12,10), (10,1,44), (11,1,44), (12,1,44), (13,3,35), (13,7,9), (14,2,19), (14,13,26)])

private theorem allocationsA15B2_split_ok6 : allocReceiptNext 15 (allocationsA15B2_split_row6).1 (allocationsA15B2_split_row6).2.1 (allocationsA15B2_split_row6).2.2 := by
  decide +kernel

private def allocationsA15B2_split_row7 : ℕ × ℕ × List (ℕ × ℕ × ℕ) := (88, 670, [(0,7,44), (1,0,39), (1,3,6), (2,10,45), (3,5,4), (3,13,40), (4,6,39), (4,9,6), (5,3,45), (6,4,38), (6,8,6), (7,3,6), (7,12,39), (8,2,2), (8,11,22), (8,14,21), (9,2,20), (9,5,4), (9,7,20), (10,9,33), (10,13,12), (11,5,10), (11,8,16), (11,10,19), (12,0,24), (12,3,10), (12,5,4), (12,6,2), (12,9,2), (12,14,2), (13,1,32), (13,4,13), (14,6,43), (14,12,2)])

private theorem allocationsA15B2_split_ok7 : allocReceiptNext 15 (allocationsA15B2_split_row7).1 (allocationsA15B2_split_row7).2.1 (allocationsA15B2_split_row7).2.2 := by
  decide +kernel

abbrev allocationsA15B2 := allocationsA15B2_archive

theorem allocationsA15B2_table_exact : allocationsA15B2 = [allocationsA15B2_split_row0, allocationsA15B2_split_row1, allocationsA15B2_split_row2, allocationsA15B2_split_row3, allocationsA15B2_split_row4, allocationsA15B2_split_row5, allocationsA15B2_split_row6, allocationsA15B2_split_row7] := rfl

theorem allocationsA15B2_checked :
    allocationsA15B2.all (fun x => decide (allocReceiptNext 15 x.1 x.2.1 x.2.2)) = true := by

  rw [allocationsA15B2_table_exact]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨allocationsA15B2_split_ok0, allocationsA15B2_split_ok1, allocationsA15B2_split_ok2, allocationsA15B2_split_ok3, allocationsA15B2_split_ok4, allocationsA15B2_split_ok5, allocationsA15B2_split_ok6, allocationsA15B2_split_ok7⟩


theorem allocationsA15B2_receipt {b r : ℕ} {arr : List (ℕ × ℕ × ℕ)}
    (h : (b,r,arr) ∈ allocationsA15B2) : allocReceiptNext 15 b r arr :=
  of_decide_eq_true (List.all_eq_true.mp allocationsA15B2_checked _ h)

#print axioms allocationsA15B2_receipt
end RectangularH3.EarlyTransport46
