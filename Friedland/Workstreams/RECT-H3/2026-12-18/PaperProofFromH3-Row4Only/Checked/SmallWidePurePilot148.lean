import SmallWideStrictPure148

namespace RectangularH3.SmallWide.CheckedCatalog148
open EarlyTransport46 RectangularH3.SmallWide.Near134
open scoped Nat
abbrev Point148 := Nat × Nat × Nat × Nat

def entryOk148 (q : Point148) : Prop :=
  let (n,b,c,k) := q
  13≤n+1 ∧ n+1≤24 ∧ 65≤b ∧ n+1≤b ∧ b<c ∧ c<Upper (n+1) b ∧
    L (n+1) b+5≤c ∧ 3*b<deficit (n+1) b c ∧ k<n+1 ∧
    scanPure b c (⟨k%(n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) = true

instance (q : Point148) : Decidable (entryOk148 q) := by
  rcases q with ⟨n,b,c,k⟩
  unfold entryOk148
  infer_instance

theorem grid_of_entry148 {n b c k : Nat} (h : entryOk148 (n,b,c,k)) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  rcases h with ⟨ha,ha',hb,hab,hbc,hu,hc,he,hk,hs⟩
  let off : Fin (n+1) := ⟨k%(n+1),Nat.mod_lt _ (by omega)⟩
  have ht : Strict (n+1) b c := ⟨by omega,hab,hbc,hu⟩
  obtain ⟨bm,ct,full⟩ := strict_head_bounds148 (by omega) hb ht hc
  exact grid_of_pure_gate off ((scanPure_iff off).mp hs) bm ct full

def pure148_0 : List Point148 := [
 (12, 65, 81, 2)
]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
theorem pure148_0_pass : pure148_0.all (fun p => decide (entryOk148 p)) = true := by decide +kernel

def checkedPureChunks148 : List (List Point148) := [pure148_0]

theorem checkedPureChunks148_pass : checkedPureChunks148.all (fun r => r.all (fun q => decide (entryOk148 q))) = true := by
  simp [checkedPureChunks148,pure148_0_pass]

theorem explicitPureGrid148 {n b c k : Nat}
    (h : (n,b,c,k) ∈ checkedPureChunks148.flatten) :
    GridSpan (n+1) b c (expected (n+1) b c) := by
  obtain ⟨r,hr,he⟩ := List.mem_flatten.mp h
  have allOK := List.all_eq_true.mp checkedPureChunks148_pass r hr
  exact grid_of_entry148 (of_decide_eq_true (List.all_eq_true.mp allOK _ he))

#print axioms explicitPureGrid148
end RectangularH3.SmallWide.CheckedCatalog148
