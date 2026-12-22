import ThirdG9MixedReceiverRows1521
import ThirdG9OddPairMasks1300

namespace RectangularH3.ThirdG9
noncomputable section

/-- Complete destination cycle: normal pairs then a genuine mixed pair
(special first and the last ordinary receiver second). -/
def g9MixedCycleAxis1616 {u v c : ℕ} (hc : c=u+1+v) (hu : u%2=1)
    (side : Bool) (j : Fin (u/2+1)) : Fin c :=
  if hj : j.val<u/2 then g9OddPairAxis1300 (by omega : u<c) ⟨j.val,hj⟩ side
  else if side then g9NativeSingletonReceiver0922 hc (⟨u-1,by omega⟩ : Fin u)
  else g9NativeSpecialReceiver0922 hc

theorem g9_mixed_cycle_axis_bin1616 {u v c : ℕ} (hc : c=u+1+v) (hu : u%2=1)
    (j : Fin (u/2+1)) :
    g9OddNativeReceiverBin0857 hc (g9MixedCycleAxis1616 hc hu false j)=
      g9OddNativeReceiverBin0857 hc (g9MixedCycleAxis1616 hc hu true j) := by
  unfold g9MixedCycleAxis1616
  by_cases hj : j.val<u/2
  · rw [dif_pos hj,dif_pos hj]
    apply (g9_odd_native_bin_eq0857 hc _ _).mpr
    left
    change 2*j.val≤u ∧ 2*j.val+1≤u ∧ (2*j.val)/2=(2*j.val+1)/2
    omega
  · rw [dif_neg hj,dif_neg hj]
    exact (g9_mixed_receiver_rows1521 hc hu).2.1

/-- On the simultaneous split, assign each selected real label once.
An incoming reservation targets the two original recipients together,
and is deleted from both ordinary sides of its own source bin. -/
theorem g9_mixed_cycle_masks1616 {u v c R : ℕ} (hc : c=u+1+v) (hu : u%2=1) (paid : Finset (Fin R))
    (bin left right : Fin (u/2+1) → Finset (Fin R))
    (bridge : Fin (u/2+1) → Fin R)
    (hPaidSep : ∀ j, Disjoint paid (bin j))
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hBridge : ∀ j, bridge j∈bin j)
    (hDis : ∀ j, Disjoint (left j) (right j))
    (hSplit : ∀ j, left j∪right j=(bin j).erase (bridge j)) :
    let recv := g9OddNativeReceiverBin0857 hc
    let P := g9MixedCycleAxis1616 hc hu false
    let Q := g9MixedCycleAxis1616 hc hu true
    ∃ target : Fin R → Finset (Fin c), ∃ star : Fin R → Option (Fin c),
      (∀ i k, k∈target i → star i=some (recv k)) ∧
      (∀ j i, i∈left j → target i={P j}) ∧
      (∀ j i, i∈right j → target i={Q j}) ∧
      (∀ j, target (bridge (g9OddBridgeSource0857 j))={P j,Q j}) ∧
      (∀ i∈paid, target i={g9NativeSpecialReceiver0922 hc}) := by
  classical
  dsimp only
  let recv := g9OddNativeReceiverBin0857 hc
  let P := g9MixedCycleAxis1616 hc hu false
  let Q := g9MixedCycleAxis1616 hc hu true
  let mem (i : Fin R) (j : Fin (u/2+1)) : Fin 3 → Prop
    | 0 => i∈left j
    | 1 => i∈right j
    | _ => i=bridge (g9OddBridgeSource0857 j)
  let src (s : Fin (u/2+1) × Fin 3) :=
    if s.2=2 then g9OddBridgeSource0857 s.1 else s.1
  have hSub (j) (i : Fin R) (h : i∈left j ∨ i∈right j) : i∈bin j ∧ i≠bridge j := by
    have h' : i∈(bin j).erase (bridge j) := by
      rw [←hSplit]
      exact Finset.mem_union.mpr h
    exact ⟨(Finset.mem_erase.mp h').2,(Finset.mem_erase.mp h').1⟩
  have hStock (i) (s : Fin (u/2+1) × Fin 3) (h : mem i s.1 s.2) : i∈bin (src s) := by
    obtain ⟨j,d⟩ := s
    fin_cases d
    · exact (hSub j i (Or.inl h)).1
    · exact (hSub j i (Or.inr h)).1
    · have he : i=bridge (g9OddBridgeSource0857 j) := h
      simpa [src,he] using hBridge (g9OddBridgeSource0857 j)
  have hUnique (i) (s k : Fin (u/2+1) × Fin 3)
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
  let dst (s : Fin (u/2+1) × Fin 3) : Finset (Fin c) :=
    if s.2=0 then {P s.1} else if s.2=1 then {Q s.1} else {P s.1,Q s.1}
  let test (i : Fin R) := ∃ s : Fin (u/2+1) × Fin 3, mem i s.1 s.2
  let target₀ (i : Fin R) : Finset (Fin c) := if h : test i then dst h.choose else ∅
  let star₀ (i : Fin R) : Option (Fin c) := if h : test i then some (recv (P h.choose.1)) else none
  have hVal (i) (s : Fin (u/2+1) × Fin 3) (h : mem i s.1 s.2) : target₀ i=dst s := by
    have ht : test i := ⟨s,h⟩
    rw [show target₀ i = (if h : test i then dst h.choose else ∅) from rfl,dif_pos ht,
      hUnique i _ _ ht.choose_spec h]
  have hRecv (j) : recv (Q j)=recv (P j) := (g9_mixed_cycle_axis_bin1616 hc hu j).symm
  have hValid (i k) (hk : k∈target₀ i) : star₀ i=some (recv k) := by
    by_cases ht : test i
    · change k ∈ (if h : test i then dst h.choose else ∅) at hk
      rw [dif_pos ht] at hk
      change (if h : test i then some (recv (P h.choose.1)) else none)=some (recv k)
      rw [dif_pos ht]
      have hPQ : k=P ht.choose.1 ∨ k=Q ht.choose.1 := by
        unfold dst at hk
        split_ifs at hk <;> simp_all
      rcases hPQ with rfl|rfl
      · rfl
      · rw [hRecv]
    · change k ∈ (if h : test i then dst h.choose else ∅) at hk
      simp [ht] at hk
  let Sp := g9NativeSpecialReceiver0922 hc
  let target (i : Fin R) : Finset (Fin c) := if i∈paid then {Sp} else target₀ i
  let star (i : Fin R) : Option (Fin c) := if i∈paid then some (recv Sp) else star₀ i
  have hPaid (i) (s : Fin (u/2+1) × Fin 3) (h : mem i s.1 s.2) : i∉paid :=
    fun ha => Finset.disjoint_left.mp (hPaidSep _) ha (hStock i s h)
  refine ⟨target,star,?_,?_,?_,?_,?_⟩
  · intro i k hk
    by_cases ht : i∈paid
    · have h : k=Sp := by simpa [target,ht] using hk
      subst k
      change star i=some (recv Sp)
      exact if_pos ht
    · exact (if_neg ht : star i=star₀ i).trans (hValid i k (by simpa [target,ht] using hk))
  · intro j i h
    exact (if_neg (hPaid i (j,0) h) : target i=target₀ i).trans
      ((hVal i (j,0) h).trans (by simp [dst,P]))
  · intro j i h
    exact (if_neg (hPaid i (j,1) h) : target i=target₀ i).trans
      ((hVal i (j,1) h).trans (by simp [dst,Q]))
  · intro j
    let x := bridge (g9OddBridgeSource0857 j)
    exact (if_neg (hPaid x (j,2) rfl) : target x=target₀ x).trans
      ((hVal x (j,2) rfl).trans (by simp [dst,P,Q]))
  · intro i hi
    exact if_pos hi

end
end RectangularH3.ThirdG9
