import ThirdG9OddPairMasks1300
import ThirdG9StepBPaymentLedger0945

namespace RectangularH3.ThirdG9
noncomputable section

/-- Assign the otherwise disjoint Step A paid centers to the special
receiver and the actual Step B marks to their native ordinary targets.
The same target and star functions are returned for both tests. -/
theorem g9_odd_joint_masks1444 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 0<t)
    (pay : Fin v → ℕ) (hPay : ∀ d, pay d<t)
    (bin left right : Fin (u/2) → Finset (Fin R))
    (bridge : Fin (u/2) → Fin R)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hUnion : ∀ j, bin j ⊆ g9DonorUnion0922
      (g9NativeSpecialStock0945 hR ::
       (List.finRange v).map (fun d => g9NativeDonorStock0922 hR ht d (pay d))))
    (hBridge : ∀ j, bridge j∈bin j)
    (hDis : ∀ j, Disjoint (left j) (right j))
    (hSplit : ∀ j, left j∪right j=(bin j).erase (bridge j)) :
    let recv := g9OddNativeReceiverBin0857 hc
    let P := fun j => g9OddPairAxis1300 (by omega : u<c) j false
    let Q := fun j => g9OddPairAxis1300 (by omega : u<c) j true
    let Sp := g9NativeSpecialReceiver0922 hc
    let paid := (Finset.univ.filter (fun d => 0<pay d)).image
      (fun d => g9NativeWeightLabel0922 hR ht d (pay d))
    ∃ target : Fin R → Finset (Fin c), ∃ star : Fin R → Option (Fin c),
      (∀ i k, k∈target i → star i=some (recv k)) ∧
      (∀ j i, i∈left j → target i={P j}) ∧
      (∀ j i, i∈right j → target i={Q j}) ∧
      (∀ j, target (bridge (g9OddBridgeSource0857 j))={P j,Q j}) ∧
      (∀ i, i∈paid ↔ target i={Sp}) := by
  classical
  dsimp only
  let recv := g9OddNativeReceiverBin0857 hc
  let P := fun j => g9OddPairAxis1300 (by omega : u<c) j false
  let Q := fun j => g9OddPairAxis1300 (by omega : u<c) j true
  let Sp := g9NativeSpecialReceiver0922 hc
  let paid := (Finset.univ.filter (fun d => 0<pay d)).image
    (fun d => g9NativeWeightLabel0922 hR ht d (pay d))
  obtain ⟨_,_,hPaidSep⟩ := g9_native_paid_centers_ledger0945 hR hc ht pay hPay
  obtain ⟨tar,st,hT,hL,hR',hB,hSupp⟩ :=
    g9_odd_actual_pair_masks1300 hc bin left right bridge hSep hBridge hDis hSplit
  let target (i : Fin R) := if i∈paid then {Sp} else tar i
  let star (i : Fin R) := if i∈paid then some (recv Sp) else st i
  have hOut (j : Fin (u/2)) (i : Fin R) (hi : i∈bin j) : i∉paid := by
    intro he
    apply Finset.disjoint_left.mp hPaidSep he
    have hh := hUnion j hi
    change i ∈ g9NativeSpecialStock0945 hR ∪
      g9DonorUnion0922 ((List.finRange v).map (fun d => g9NativeDonorStock0922 hR ht d (pay d))) at hh
    rwa [Finset.union_comm] at hh
  have hSides (j : Fin (u/2)) (i : Fin R) (hi : i∈left j ∨ i∈right j) : i∉paid := by
    apply hOut j i
    apply Finset.mem_of_mem_erase (a:=bridge j)
    rw [←hSplit]
    exact Finset.mem_union.mpr hi
  have hPSp (j : Fin (u/2)) : P j ≠ Sp := by
    intro hh
    have h := congrArg Fin.val hh
    change 2*j.val=u at h
    have := j.isLt
    omega
  have hQSp (j : Fin (u/2)) : Q j ≠ Sp := by
    intro hh
    have h := congrArg Fin.val hh
    change 2*j.val+1=u at h
    have := j.isLt
    omega
  refine ⟨target,star,?_,?_,?_,?_,?_⟩
  · intro i k hk
    by_cases hp : i∈paid
    · have he : k=Sp := by simpa [target,hp] using hk
      simp [star,hp,he,recv]
    · exact (if_neg hp : star i=st i).trans (hT i k (by simpa [target,hp] using hk))
  · intro j i hi
    exact (if_neg (hSides j i (Or.inl hi)) : target i=tar i).trans (hL j i hi)
  · intro j i hi
    exact (if_neg (hSides j i (Or.inr hi)) : target i=tar i).trans (hR' j i hi)
  · intro j
    let e := g9OddBridgeSource0857 j
    exact (if_neg (hOut e (bridge e) (hBridge e)) : target (bridge e)=tar (bridge e)).trans (hB j)
  · intro i
    constructor
    · exact fun hi => if_pos hi
    · intro he
      by_contra hn
      have ht' : tar i={Sp} := (if_neg hn : target i=tar i).symm.trans he
      have hs := hSupp i (by rw [ht']; simp)
      obtain ⟨j,hi|hi|hi⟩ := hs
      · have h := hL j i hi
        have hh : P j∈({Sp}:Finset (Fin c)) := by rw [←ht',h]; simp [P]
        exact hPSp j (Finset.mem_singleton.mp hh)
      · have h := hR' j i hi
        have hh : Q j∈({Sp}:Finset (Fin c)) := by rw [←ht',h]; simp [Q]
        exact hQSp j (Finset.mem_singleton.mp hh)
      · subst i
        have hh : P j∈({Sp}:Finset (Fin c)) := by rw [←ht',hB]; simp [P]
        exact hPSp j (Finset.mem_singleton.mp hh)

end
end RectangularH3.ThirdG9
