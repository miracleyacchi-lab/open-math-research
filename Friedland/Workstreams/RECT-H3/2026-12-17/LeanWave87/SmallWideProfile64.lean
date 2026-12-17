import SmallWideShift61

namespace RectangularH3.SmallWide

def profD (a D h i : Nat) : ℤ :=
  let u := fun k => (k*h/a : Nat)
  (D : ℤ) + (u (i+2) : ℤ) - u i

def profF (a h i : Nat) : ℤ :=
  -(((i+1)*h%a : Nat) : ℤ) - 2*(((i+2)*h%a : Nat) : ℤ) - (((i+3)*h%a : Nat) : ℤ)

def profGate (a D y h : Nat) : Bool :=
  let t := 2*D+y
  let e := (a : ℤ)*y-4*h
  decide (0<y ∧ 0<h ∧ 3≤t ∧ 0<e ∧
    e*(1200+2*(a : ℤ)-4+t)≤(a : ℤ)*t*(2*(a : ℤ)-4+t))

def profPair (a D y h i j : Nat) : Bool :=
  let O := 2*D+y+a+2
  let p := D+a+2
  let di := profD a D h i
  let dj := profD a D h j
  let f := (a : ℤ)*di-profF a h i+profF a h j
  decide (0≤f ∧ (a : ℤ)*(O+(di+dj)*p)≤300*f)

def profCheck (a D y h : Nat) : Bool :=
  if profGate a D y h then
    (List.range a).all fun i =>
      decide (2≤profD a D h i) && (List.range a).all (profPair a D y h i)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD0 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 0 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD1 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 1 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD2 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 2 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD3 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 3 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD4 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 4 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD5 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 5 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD6 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 6 y)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checkD7 :
    ((List.range 5).all fun y => (List.range 13).all (profCheck 13 7 y)) = true := by decide

theorem profile13_checked :
    ((List.range 8).all fun D => (List.range 5).all fun y =>
      (List.range 13).all (profCheck 13 D y)) = true := by
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    checkD0, checkD1, checkD2, checkD3, checkD4, checkD5, checkD6, checkD7]

theorem profile13_room {D y h : Nat} (dD : D<8) (dy : y<5) (dh : h<13)
    (gate : profGate 13 D y h=true) (m : ℤ) (hm : 300≤m)
    (C : Fin 13 → ℤ)
    (osc : ∀ i j : Fin 13, 13*(C i-C j) ≤
      m*(profF 13 h i.val-profF 13 h j.val)+13*(2*D+y+13+2 : ℕ)) :
    ∃ offset : ℤ, ∀ i, 2≤profD 13 D h i.val ∧
      profD 13 D h i.val*(D+13+2 : ℕ)≤C i+offset ∧
      C i+offset≤profD 13 D h i.val*(m-(D+13+2 : ℕ)) := by
  have hD := List.all_eq_true.mp profile13_checked D (List.mem_range.mpr dD)
  have hy := List.all_eq_true.mp hD y (List.mem_range.mpr dy)
  have hh := List.all_eq_true.mp hy h (List.mem_range.mpr dh)
  simp only [profCheck,gate,if_true] at hh
  have rows (i : Fin 13) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hh i.val (List.mem_range.mpr i.isLt))
  have pairs (i j : Fin 13) := of_decide_eq_true
    (List.all_eq_true.mp (rows i).2 j.val (List.mem_range.mpr j.isLt))
  obtain ⟨u,hu⟩ := common_shift 13 300 m (↑(2*D+y+13+2 : ℕ)) (↑(D+13+2 : ℕ))
    (fun i : Fin 13 => profD 13 D h i.val) (fun i => profF 13 h i.val) C
    (by decide) hm osc (fun i j => (pairs i j).2) (fun i j => (pairs i j).1)
  exact ⟨u, fun i => ⟨of_decide_eq_true (rows i).1,hu i⟩⟩

#print axioms profile13_room
end RectangularH3.SmallWide
