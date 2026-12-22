import ThirdG9StepBOddBins0857
import ThirdG9StepBMaskedBins0857

namespace RectangularH3.ThirdG9
noncomputable section

/-- Consecutive ordinary opposite recipients use the original receiver labels. -/
def g9OddPairAxis1300 {u c : ℕ} (hu : u<c) (j : Fin (u/2)) (side : Bool) : Fin c :=
  ⟨2*j.val+(if side then 1 else 0),by have := j.isLt; split <;> omega⟩

/-- On the simultaneous split, assign each selected real label once.
An incoming reservation targets the two original recipients together,
and is deleted from both ordinary sides of its own source bin. -/
theorem g9_odd_actual_pair_masks1300 {u v c R : ℕ} (hc : c=u+1+v)
    (bin left right : Fin (u/2) → Finset (Fin R))
    (bridge : Fin (u/2) → Fin R)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hBridge : ∀ j, bridge j∈bin j)
    (hDis : ∀ j, Disjoint (left j) (right j))
    (hSplit : ∀ j, left j∪right j=(bin j).erase (bridge j)) :
    let recv := g9OddNativeReceiverBin0857 hc
    let P := fun j => g9OddPairAxis1300 (by omega : u<c) j false
    let Q := fun j => g9OddPairAxis1300 (by omega : u<c) j true
    ∃ target : Fin R → Finset (Fin c), ∃ star : Fin R → Option (Fin c),
      (∀ i k, k∈target i → star i=some (recv k)) ∧
      (∀ j i, i∈left j → target i={P j}) ∧
      (∀ j i, i∈right j → target i={Q j}) ∧
      (∀ j, target (bridge (g9OddBridgeSource0857 j))={P j,Q j}) ∧
      (∀ i, target i≠∅ → (∃ j, i∈left j ∨ i∈right j ∨ i=bridge (g9OddBridgeSource0857 j))) := by
  classical
  dsimp only
  let recv := g9OddNativeReceiverBin0857 hc
  let P := fun j => g9OddPairAxis1300 (by omega : u<c) j false
  let Q := fun j => g9OddPairAxis1300 (by omega : u<c) j true
  let mem (i : Fin R) (j : Fin (u/2)) : Fin 3 → Prop
    | 0 => i∈left j
    | 1 => i∈right j
    | _ => i=bridge (g9OddBridgeSource0857 j)
  let src (s : Fin (u/2) × Fin 3) :=
    if s.2=2 then g9OddBridgeSource0857 s.1 else s.1
  have hSub (j) (i : Fin R) (h : i∈left j ∨ i∈right j) : i∈bin j ∧ i≠bridge j := by
    have h' : i∈(bin j).erase (bridge j) := by
      rw [←hSplit]
      exact Finset.mem_union.mpr h
    exact ⟨(Finset.mem_erase.mp h').2,(Finset.mem_erase.mp h').1⟩
  have hStock (i) (s : Fin (u/2) × Fin 3) (h : mem i s.1 s.2) : i∈bin (src s) := by
    obtain ⟨j,d⟩ := s
    fin_cases d
    · exact (hSub j i (Or.inl h)).1
    · exact (hSub j i (Or.inr h)).1
    · have he : i=bridge (g9OddBridgeSource0857 j) := h
      simpa [src,he] using hBridge (g9OddBridgeSource0857 j)
  have hUnique (i) (s k : Fin (u/2) × Fin 3)
      (hs : mem i s.1 s.2) (hk : mem i k.1 k.2) : s=k := by
    have he : src s=src k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hSep hn) (hStock i s hs) (hStock i k hk)
    obtain ⟨j,p⟩ := s
    obtain ⟨l,q⟩ := k
    fin_cases p <;> fin_cases q
    all_goals try
      have hj : j=l := by simpa [src] using he
      subst l
      first
      | rfl
      | exact (Finset.disjoint_left.mp (hDis j) hs hk).elim
      | exact (Finset.disjoint_left.mp (hDis j) hk hs).elim
    · have hj : j=g9OddBridgeSource0857 l := by simpa [src] using he
      have hi : i=bridge (g9OddBridgeSource0857 l) := hk
      exact ((hSub j i (Or.inl hs)).2 (hi.trans (congrArg bridge hj).symm)).elim
    · have hj : j=g9OddBridgeSource0857 l := by simpa [src] using he
      have hi : i=bridge (g9OddBridgeSource0857 l) := hk
      exact ((hSub j i (Or.inr hs)).2 (hi.trans (congrArg bridge hj).symm)).elim
    · have hj : g9OddBridgeSource0857 j=l := by simpa [src] using he
      have hi : i=bridge (g9OddBridgeSource0857 j) := hs
      exact ((hSub l i (Or.inl hk)).2 (hi.trans (congrArg bridge hj))).elim
    · have hj : g9OddBridgeSource0857 j=l := by simpa [src] using he
      have hi : i=bridge (g9OddBridgeSource0857 j) := hs
      exact ((hSub l i (Or.inr hk)).2 (hi.trans (congrArg bridge hj))).elim
    · have hh : g9OddBridgeSource0857 j=g9OddBridgeSource0857 l := by simpa [src] using he
      have hj := g9_odd_bridge_source_injective0857 _ hh
      subst l
      rfl
  let dst (s : Fin (u/2) × Fin 3) : Finset (Fin c) :=
    if s.2=0 then {P s.1} else if s.2=1 then {Q s.1} else {P s.1,Q s.1}
  let test (i : Fin R) := ∃ s : Fin (u/2) × Fin 3, mem i s.1 s.2
  let target (i : Fin R) : Finset (Fin c) := if h : test i then dst h.choose else ∅
  let star (i : Fin R) : Option (Fin c) := if h : test i then some (recv (P h.choose.1)) else none
  have hVal (i) (s : Fin (u/2) × Fin 3) (h : mem i s.1 s.2) : target i=dst s := by
    have ht : test i := ⟨s,h⟩
    rw [show target i = (if h : test i then dst h.choose else ∅) from rfl,dif_pos ht,
      hUnique i _ _ ht.choose_spec h]
  have hRecv (j) : recv (Q j)=recv (P j) := by
    apply (g9_odd_native_bin_eq0857 hc _ _).mpr
    left
    have hh := j.isLt
    change 2*j.val+1≤u ∧ 2*j.val+0≤u ∧ (2*j.val+1)/2=(2*j.val+0)/2
    omega
  refine ⟨target,star,?_,?_,?_,?_,?_⟩
  · intro i k hk
    by_cases ht : test i
    · change k ∈ (if h : test i then dst h.choose else ∅) at hk
      rw [dif_pos ht] at hk
      change (if h : test i then some (recv (P h.choose.1)) else none) = some (recv k)
      rw [dif_pos ht]
      have hPQ : k=P ht.choose.1 ∨ k=Q ht.choose.1 := by
        unfold dst at hk
        split_ifs at hk <;> simp_all
      rcases hPQ with rfl|rfl
      · rfl
      · rw [hRecv]
    · change k ∈ (if h : test i then dst h.choose else ∅) at hk
      simp [ht] at hk
  · intro j i h
    exact (hVal i (j,0) h).trans (by simp [dst,P])
  · intro j i h
    exact (hVal i (j,1) h).trans (by simp [dst,Q])
  · intro j
    exact (hVal _ (j,2) rfl).trans (by simp [dst,P,Q])
  · intro i h
    have ht : test i := by
      by_contra hn
      apply h
      simp [target,hn]
    obtain ⟨⟨j,k⟩,hk⟩ := ht
    refine ⟨j,?_⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)

end
end RectangularH3.ThirdG9
