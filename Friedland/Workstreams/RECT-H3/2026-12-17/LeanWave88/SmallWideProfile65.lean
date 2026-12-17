import SmallWideProfile64
namespace RectangularH3.SmallWide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D0 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 0 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D1 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 1 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D2 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 2 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D3 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 3 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D4 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 4 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D5 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 5 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D6 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 6 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA14D7 :
    ((List.range 5).all fun y => (List.range 14).all (profCheck 14 7 y)) = true := by decide

theorem profile14_checked :
    ((List.range 8).all fun D => (List.range 5).all fun y =>
      (List.range 14).all (profCheck 14 D y)) = true := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    checkA14D0, checkA14D1, checkA14D2, checkA14D3, checkA14D4, checkA14D5, checkA14D6, checkA14D7]

theorem profile14_room {D y h : Nat} (dD : D<8) (dy : y<5) (dh : h<14)
    (gate : profGate 14 D y h=true) (m : ℤ) (hm : 300≤m)
    (C : Fin 14 → ℤ)
    (osc : ∀ i j : Fin 14, 14*(C i-C j) ≤
      m*(profF 14 h i.val-profF 14 h j.val)+14*(2*D+y+14+2 : ℕ)) :
    ∃ offset : ℤ, ∀ i, 2≤profD 14 D h i.val ∧
      profD 14 D h i.val*(D+14+2 : ℕ)≤C i+offset ∧
      C i+offset≤profD 14 D h i.val*(m-(D+14+2 : ℕ)) := by
  have hD := List.all_eq_true.mp profile14_checked D (List.mem_range.mpr dD)
  have hy := List.all_eq_true.mp hD y (List.mem_range.mpr dy)
  have hh := List.all_eq_true.mp hy h (List.mem_range.mpr dh)
  simp only [profCheck,gate,if_true] at hh
  have rows (i : Fin 14) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hh i.val (List.mem_range.mpr i.isLt))
  have pairs (i j : Fin 14) := of_decide_eq_true
    (List.all_eq_true.mp (rows i).2 j.val (List.mem_range.mpr j.isLt))
  obtain ⟨u,hu⟩ := common_shift 14 300 m (↑(2*D+y+14+2 : ℕ)) (↑(D+14+2 : ℕ))
    (fun i : Fin 14 => profD 14 D h i.val) (fun i => profF 14 h i.val) C
    (by decide) hm osc (fun i j => (pairs i j).2) (fun i j => (pairs i j).1)
  exact ⟨u, fun i => ⟨of_decide_eq_true (rows i).1,hu i⟩⟩

#print axioms profile14_room
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D0 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 0 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D1 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 1 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D2 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 2 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D3 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 3 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D4 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 4 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D5 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 5 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D6 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 6 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkA16D7 :
    ((List.range 5).all fun y => (List.range 16).all (profCheck 16 7 y)) = true := by decide

theorem profile16_checked :
    ((List.range 8).all fun D => (List.range 5).all fun y =>
      (List.range 16).all (profCheck 16 D y)) = true := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    checkA16D0, checkA16D1, checkA16D2, checkA16D3, checkA16D4, checkA16D5, checkA16D6, checkA16D7]

theorem profile16_room {D y h : Nat} (dD : D<8) (dy : y<5) (dh : h<16)
    (gate : profGate 16 D y h=true) (m : ℤ) (hm : 300≤m)
    (C : Fin 16 → ℤ)
    (osc : ∀ i j : Fin 16, 16*(C i-C j) ≤
      m*(profF 16 h i.val-profF 16 h j.val)+16*(2*D+y+16+2 : ℕ)) :
    ∃ offset : ℤ, ∀ i, 2≤profD 16 D h i.val ∧
      profD 16 D h i.val*(D+16+2 : ℕ)≤C i+offset ∧
      C i+offset≤profD 16 D h i.val*(m-(D+16+2 : ℕ)) := by
  have hD := List.all_eq_true.mp profile16_checked D (List.mem_range.mpr dD)
  have hy := List.all_eq_true.mp hD y (List.mem_range.mpr dy)
  have hh := List.all_eq_true.mp hy h (List.mem_range.mpr dh)
  simp only [profCheck,gate,if_true] at hh
  have rows (i : Fin 16) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hh i.val (List.mem_range.mpr i.isLt))
  have pairs (i j : Fin 16) := of_decide_eq_true
    (List.all_eq_true.mp (rows i).2 j.val (List.mem_range.mpr j.isLt))
  obtain ⟨u,hu⟩ := common_shift 16 300 m (↑(2*D+y+16+2 : ℕ)) (↑(D+16+2 : ℕ))
    (fun i : Fin 16 => profD 16 D h i.val) (fun i => profF 16 h i.val) C
    (by decide) hm osc (fun i j => (pairs i j).2) (fun i j => (pairs i j).1)
  exact ⟨u, fun i => ⟨of_decide_eq_true (rows i).1,hu i⟩⟩

#print axioms profile16_room
end RectangularH3.SmallWide
