import ThirdG9StepBOddGlobal1012
import ThirdG9StepBOddBins0857
import ThirdG9StepBEvenNativeStock0945

namespace RectangularH3.ThirdG9
open scoped BigOperators
noncomputable section

/-- An incoming bridge is the penultimate-to-last edge in the actual source
donor's chronology. The first endpoint is reserved in another bin and the
second has weight zero, hence neither can be an ordinary selected mark in
the receiving bin. The latter conclusion is derived from stock provenance. -/
theorem g9_odd_incoming_clean1300 {u s v t R c m : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (ht : 4≤t) (hm : 2≤m)
    (pay : Fin v → ℕ) (hp : ∀ d, pay d<t) (hcPay : ∀ d, pay d=0 ∨ 3≤pay d)
    (bin : Fin m → Finset (Fin R)) (reserve : Fin m → Fin v)
    (hSep : Pairwise (fun j k => Disjoint (bin j) (bin k)))
    (hRes : ∀ i, g9NativeDonorStock0922 hR (by omega) (reserve i) (pay (reserve i)) ⊆ bin i)
    (hUnion : ∀ i, bin i ⊆ g9DonorUnion0922
       (g9NativeSpecialStock0945 hR ::
          (List.finRange v).map (fun d => g9NativeDonorStock0922 hR (by omega) d (pay d))))
    (j : Fin m) (P Q : Fin c) (hP : P.val≤u) (hQ : Q.val≤u) :
    let d := reserve (g9OddBridgeSource0857 j)
    let i := g9NativeWeightLabel0922 hR (by omega) d 1
    let k := g9NativeWeightLabel0922 hR (by omega) d 0
    let own := g9NativePhysicalOwners0331 hR hc
    i ∈ bin (g9OddBridgeSource0857 j) ∧ i ∉ bin j ∧ k ∉ bin j ∧
      own i = own k ∧ own i ≠ P ∧ own i ≠ Q ∧
      g9NativePhysicalOrder0331 hR i < g9NativePhysicalOrder0331 hR k := by
  classical
  dsimp only
  let d := reserve (g9OddBridgeSource0857 j)
  let i := g9NativeWeightLabel0922 hR (by omega) d 1
  let k := g9NativeWeightLabel0922 hR (by omega) d 0
  let own := g9NativePhysicalOwners0331 hR hc
  have hi := hRes _ (g9_native_complete_seed1012 hR hc ht pay hp hcPay d).1
  have hk0 : g9NativeTwoSizeWeight0945 hR hc k=0 :=
    g9_native_donor_two_size_weight0945 hR hc (by omega) d (by omega)
  have hPos (x : Fin R) (hx : x∈bin j) : 0 < g9NativeTwoSizeWeight0945 hR hc x := by
    obtain ⟨B,hB,hxB⟩ := (g9_mem_donor_union_iff0945 _ _).mp (hUnion j hx)
    rcases List.mem_cons.mp hB with hB|hB
    · subst B
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hxB
      rw [(g9_native_special_stock_label0945 hR hc l).2]
      have hf := (Finset.mem_filter.mp hl).2
      omega
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hB
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hxB
      obtain ⟨hw1,hwt,_⟩ := g9_trimmed_donor_mem0857.mp hw
      rw [g9_native_donor_two_size_weight0945 hR hc (by omega) e (by omega)]
      omega
  have hio : own i = g9_native_t_donor0453 hc d := g9_native_t_labels_owner0453 hR hc d _
  have hko : own k = g9_native_t_donor0453 hc d := g9_native_t_labels_owner0453 hR hc d _
  have hout (p : Fin c) (hp : p.val≤u) : own i ≠ p := by
    intro he
    have hh := congrArg Fin.val (hio.symm.trans he)
    change u+1+d.val=p.val at hh
    omega
  refine ⟨hi, fun hj => Finset.disjoint_left.mp
    (hSep (g9_odd_bridge_source_other0857 hm j)) hi hj, ?_,
    hio.trans hko.symm,hout P hP,hout Q hQ,?_⟩
  · intro h
    have hh := hPos k h
    omega
  · change g9NativePhysicalOrder0331 hR
        (g9_native_t_labels0453 hR d ⟨t-1-1,by omega⟩) <
      g9NativePhysicalOrder0331 hR
        (g9_native_t_labels0453 hR d ⟨t-1-0,by omega⟩)
    rw [g9_native_t_labels_order0453,g9_native_t_labels_order0453]
    simp only
    omega

end
end RectangularH3.ThirdG9
