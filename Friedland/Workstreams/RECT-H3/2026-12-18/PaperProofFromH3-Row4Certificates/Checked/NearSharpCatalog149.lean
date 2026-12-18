import NearSharp148

namespace RectangularH3.SmallWide.Near134
open RectangularH3.SmallWide.Near133 EarlyTransport46
open scoped Nat
abbrev SharpDatum149 := Nat × Nat × Nat × Nat × List Nat × List Nat

def sharpRow149 (n b c : Nat) (k : Fin (n+1)) (y s : Fin (n+1) → Nat)
    (i : Fin (n+1)) : Prop :=
  2≤degree (n+1) b c i ∧
  degree (n+1) b c i+2≤roomMin (n+1) b c k i ∧
  2*degree (n+1) b c i+3≤owners (n+1) b c i ∧
  (owners (n+1) b c i-(2*degree (n+1) b c i+3)) ⌈/⌉ roomMin (n+1) b c k i ≤
    (owners (n+1) b c i-(2*degree (n+1) b c i+3))/(degree (n+1) b c i+1) ∧
  (2≤y i ∧ y i+2≤owners (n+1) b c i*degree (n+1) b c i) ∧
  ((y i:ℤ)-y ((finRotate (n+1)).symm i) =
    (owners (n+1) b c i*degree (n+1) b c i : ℕ) -
      demand (n+1) b c (finCycle k i) - s (finCycle k i)) ∧
  (owners (n+1) b c (firstSource (finCycle k) i)+
      owners (n+1) b c (secondSource (finRotate (n+1)) (finCycle k) i)+s i+
      (slots (n+1) b c i-1)*height (d:=degree (n+1) b c) (finRotate (n+1)) (finCycle k) i <
      N (r:=rank (n+1) b c) (M:=owners (n+1) b c) (finRotate (n+1)) i+slots (n+1) b c i)

instance (n b c : Nat) (k : Fin (n+1)) (y s : Fin (n+1) → Nat) (i : Fin (n+1)) :
    Decidable (sharpRow149 n b c k y s i) := by
  unfold sharpRow149
  infer_instance

def finRead149 {n : Nat} (xs : List Nat) (i : Fin n) : Nat := xs[i.val]?.getD 0

def sharpReceipt149 (u : SharpDatum149) : Prop :=
  let (n,b,c,k,y,s) := u
  13≤n+1 ∧ n+1≤24 ∧ 65≤b ∧ L (n+1) b+5≤c ∧ c+6≤2*L (n+1) b ∧
  3*b<deficit (n+1) b c ∧ 2≤k ∧ k+2≤n+1 ∧
  y.length=n+1 ∧ s.length=n+1 ∧
  ((List.finRange (n+1)).all (fun i =>
    decide (sharpRow149 n b c (⟨k%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1))
      (finRead149 y) (finRead149 s) i))) = true

instance (u : SharpDatum149) : Decidable (sharpReceipt149 u) := by
  rcases u with ⟨n,b,c,k,y,s⟩
  unfold sharpReceipt149
  infer_instance

theorem grid_of_sharpReceipt149 {n b c k : Nat} {y s : List Nat}
    (h : sharpReceipt149 (n,b,c,k,y,s)) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  rcases h with ⟨ha,ha',hb,hc,hu,he,hk,hk',hy,hs,hyes⟩
  let off : Fin (n+1) := ⟨k%(n+1), Nat.mod_lt _ (by omega)⟩
  have hval : off.val=k := Nat.mod_eq_of_lt (by omega)
  have row (i : Fin (n+1)) : sharpRow149 n b c off (finRead149 y) (finRead149 s) i :=
    of_decide_eq_true (List.all_eq_true.mp hyes i (List.mem_finRange i))
  apply grid_of_sharp_flexible_pure (by omega) hb hc hu off (finRead149 y) (finRead149 s)
  exact ⟨by omega,by omega,fun i=>(row i).1,fun i=>(row i).2.1,fun i=>(row i).2.2.1,
    fun i=>(row i).2.2.2.1,fun i=>(row i).2.2.2.2.1,fun i=>(row i).2.2.2.2.2.1,
    fun i=>(row i).2.2.2.2.2.2⟩

def sharpChunk149_0 : List SharpDatum149 := [(12,65,104,2,[2, 13, 30, 30, 30, 2, 13, 30, 30, 30, 30, 30, 30],[20, 11, 0, 0, 10, 20, 11, 0, 0, 10, 20, 11, 27]),
(12,65,105,2,[21, 39, 33, 19, 21, 39, 33, 19, 2, 20, 39, 33, 19],[0, 0, 0, 32, 0, 0, 0, 32, 0, 0, 19, 32, 31]),
(12,65,106,2,[2, 27, 52, 75, 78, 81, 84, 87, 90, 93, 96, 64, 25],[0, 0, 0, 0, 0, 2, 22, 22, 22, 22, 22, 22, 22]),
(12,66,105,2,[119, 106, 93, 80, 67, 54, 41, 28, 15, 2, 44, 96, 132],[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_0_pass : sharpChunk149_0.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunk149_1 : List SharpDatum149 := [(12,66,106,2,[41, 2, 19, 45, 55, 16, 33, 59, 69, 30, 47, 73, 80],[0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
(12,66,107,2,[26, 26, 10, 2, 2, 43, 43, 27, 19, 19, 50, 50, 34],[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]),
(12,67,106,2,[2, 5, 25, 38, 38, 2, 5, 25, 38, 38, 38, 38, 38],[13, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 20]),
(12,67,107,2,[2, 45, 31, 8, 2, 45, 31, 8, 2, 42, 45, 31, 8],[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 40])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_1_pass : sharpChunk149_1.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunk149_2 : List SharpDatum149 := [(12,67,108,2,[2, 19, 36, 53, 70, 87, 104, 121, 124, 124, 124, 83, 34],[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 17, 17]),
(12,68,107,2,[62, 42, 22, 2, 25, 56, 82, 62, 42, 22, 25, 56, 82],[16, 4, 0, 0, 0, 0, 13, 16, 4, 0, 0, 0, 33]),
(12,68,108,2,[2, 12, 32, 35, 45, 49, 49, 49, 49, 49, 49, 49, 49],[20, 3, 0, 0, 0, 0, 0, 16, 3, 10, 20, 3, 10]),
(12,68,109,2,[9, 2, 36, 29, 56, 49, 56, 49, 56, 49, 56, 49, 25],[0, 0, 0, 0, 0, 0, 7, 0, 27, 0, 27, 0, 27])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_2_pass : sharpChunk149_2.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunk149_3 : List SharpDatum149 := [(13,65,106,2,[45, 45, 37, 2, 45, 45, 41, 45, 45, 37, 2, 45, 45, 41],[3, 0, 8, 3, 4, 47, 17, 3, 0, 8, 3, 4, 47, 17]),
(13,65,107,2,[2, 37, 67, 67, 67, 44, 15, 2, 37, 67, 67, 67, 44, 15],[0, 0, 0, 0, 5, 35, 35, 0, 0, 0, 0, 5, 35, 35]),
(13,65,108,2,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],[10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10]),
(13,66,108,2,[40, 43, 37, 36, 34, 28, 20, 18, 12, 4, 2, 43, 43, 37],[10, 0, 0, 7, 0, 4, 12, 0, 11, 12, 0, 11, 12, 11])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_3_pass : sharpChunk149_3.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunk149_4 : List SharpDatum149 := [(13,66,109,2,[2, 18, 2, 18, 2, 18, 2, 18, 2, 18, 2, 18, 2, 18],[0, 11, 0, 11, 0, 11, 0, 11, 0, 11, 0, 11, 0, 11]),
(13,68,111,2,[7, 26, 2, 21, 28, 31, 31, 7, 26, 2, 21, 28, 31, 31],[24, 19, 0, 0, 0, 0, 28, 24, 19, 0, 0, 0, 0, 28]),
(13,68,112,2,[37, 37, 30, 2, 37, 37, 30, 37, 37, 30, 2, 37, 37, 30],[0, 0, 2, 0, 0, 37, 25, 0, 0, 2, 0, 0, 37, 25]),
(13,68,113,2,[2, 21, 41, 61, 81, 54, 21, 2, 21, 41, 61, 81, 54, 21],[0, 0, 2, 15, 14, 14, 14, 0, 0, 2, 15, 14, 14, 14])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_4_pass : sharpChunk149_4.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunk149_5 : List SharpDatum149 := [(14,68,113,2,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],[10, 4, 20, 10, 4, 20, 10, 4, 20, 10, 4, 20, 10, 4, 20]),
(14,68,114,2,[2, 43, 47, 30, 8, 2, 43, 47, 30, 8, 2, 43, 47, 30, 8],[0, 0, 0, 4, 41, 0, 0, 0, 4, 41, 0, 0, 0, 4, 41]),
(14,68,115,2,[2, 21, 40, 59, 78, 97, 116, 126, 126, 126, 126, 126, 126, 82, 34],[0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 19, 19, 19, 19, 19]),
(15,68,115,2,[2, 36, 29, 18, 2, 36, 29, 18, 2, 36, 29, 18, 2, 36, 29, 18],[0, 0, 21, 22, 0, 0, 21, 22, 0, 0, 21, 22, 0, 0, 21, 22])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_5_pass : sharpChunk149_5.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunk149_6 : List SharpDatum149 := [(15,68,116,2,[2, 32, 62, 92, 94, 94, 60, 23, 2, 32, 62, 92, 94, 94, 60, 23],[0, 0, 0, 0, 0, 0, 28, 30, 0, 0, 0, 0, 0, 0, 28, 30]),
(15,68,117,2,[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sharpChunk149_6_pass : sharpChunk149_6.all (fun q=>decide (sharpReceipt149 q)) = true := by decide +kernel

def sharpChunks149 : List (List SharpDatum149) := [sharpChunk149_0, sharpChunk149_1, sharpChunk149_2, sharpChunk149_3, sharpChunk149_4, sharpChunk149_5, sharpChunk149_6]

theorem sharpChunks149_pass : sharpChunks149.all (fun r=>r.all fun q=>decide (sharpReceipt149 q)) = true := by
  simp [sharpChunks149,sharpChunk149_0_pass, sharpChunk149_1_pass, sharpChunk149_2_pass, sharpChunk149_3_pass, sharpChunk149_4_pass, sharpChunk149_5_pass, sharpChunk149_6_pass]

theorem explicitSharpGrid149 {n b c k : Nat} {y s : List Nat}
    (h : (n,b,c,k,y,s) ∈ sharpChunks149.flatten) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  obtain ⟨r,hr,he⟩ := List.mem_flatten.mp h
  have allOK := List.all_eq_true.mp sharpChunks149_pass r hr
  exact grid_of_sharpReceipt149 (of_decide_eq_true (List.all_eq_true.mp allOK _ he))

#print axioms explicitSharpGrid149
end RectangularH3.SmallWide.Near134
