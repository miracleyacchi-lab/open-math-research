import SmallWideFastGate148

namespace RectangularH3.SmallWide.CheckedCatalog148
open EarlyTransport46 RectangularH3.SmallWide.Near134
open scoped Nat
abbrev Point148 := Nat × Nat × Nat × Nat × Int

def entryOk148 (q : Point148) : Prop :=
  let (n,b,c,k,z) := q
  13≤n+1 ∧ n+1≤24 ∧ 65≤b ∧ n+1≤b ∧ b<c ∧ c<Upper (n+1) b ∧
    L (n+1) b+5≤c ∧ 3*b<deficit (n+1) b c ∧ k<n+1 ∧
    fastShift148 b c (⟨k%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) z = true

instance (q : Point148) : Decidable (entryOk148 q) := by
  rcases q with ⟨n,b,c,k,z⟩
  unfold entryOk148
  infer_instance

theorem grid_of_entry148 {n b c k : Nat} {z : Int} (h : entryOk148 (n,b,c,k,z)) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  rcases h with ⟨ha,ha',hb,hab,hbc,hu,hc,he,hk,hs⟩
  let off : Fin (n+1) := ⟨k%(n+1),Nat.mod_lt _ (by omega)⟩
  have ht : Strict (n+1) b c := ⟨by omega,hab,hbc,hu⟩
  exact grid_of_fastShift148 (by omega) hb ht hc off z hs

def pure148_0 : List Point148 := [
 (12, 65, 81, 2, 59),
 (12, 65, 82, 2, 26),
 (12, 65, 83, 2, 2),
 (12, 65, 84, 2, 92),
 (12, 65, 85, 2, 36),
 (12, 65, 86, 2, 64)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_0_pass : pure148_0.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def pure148_1 : List Point148 := [
 (12, 65, 87, 2, 30),
 (12, 65, 88, 2, 30),
 (12, 65, 89, 2, 119),
 (12, 65, 90, 2, 49),
 (12, 65, 91, 2, 31),
 (12, 65, 92, 2, 50)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_1_pass : pure148_1.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def pure148_2 : List Point148 := [
 (12, 65, 93, 2, 32),
 (12, 65, 94, 2, 2),
 (12, 65, 95, 2, 99),
 (12, 65, 96, 2, 51),
 (12, 65, 97, 2, 34),
 (12, 65, 98, 2, 51)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_2_pass : pure148_2.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def pure148_3 : List Point148 := [
 (12, 65, 99, 2, 34),
 (12, 65, 100, 2, 2),
 (12, 65, 101, 2, 103),
 (12, 65, 102, 2, 53),
 (12, 65, 103, 2, 36),
 (13, 65, 82, 2, 44)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_3_pass : pure148_3.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def pure148_4 : List Point148 := [
 (13, 65, 83, 2, 28),
 (13, 65, 84, 4, 27),
 (13, 65, 85, 2, 86),
 (13, 65, 86, 2, 40),
 (13, 65, 87, 2, 13),
 (13, 65, 88, 2, 24)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_4_pass : pure148_4.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def pure148_5 : List Point148 := [
 (13, 65, 89, 2, 19),
 (13, 65, 90, 2, 123)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_5_pass : pure148_5.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def checkedPureChunks148 : List (List Point148) := [pure148_0, pure148_1, pure148_2, pure148_3, pure148_4, pure148_5]

theorem checkedPureChunks148_pass : checkedPureChunks148.all (fun r => r.all (fun q => decide (entryOk148 q))) = true := by
  simp [checkedPureChunks148,pure148_0_pass, pure148_1_pass, pure148_2_pass, pure148_3_pass, pure148_4_pass, pure148_5_pass]

theorem explicitPureGrid148 {n b c k : Nat} {z : Int}
    (h : (n,b,c,k,z) ∈ checkedPureChunks148.flatten) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  obtain ⟨r,hr,he⟩ := List.mem_flatten.mp h
  have allOK := List.all_eq_true.mp checkedPureChunks148_pass r hr
  exact grid_of_entry148 (of_decide_eq_true (List.all_eq_true.mp allOK _ he))

#print axioms explicitPureGrid148
end RectangularH3.SmallWide.CheckedCatalog148
