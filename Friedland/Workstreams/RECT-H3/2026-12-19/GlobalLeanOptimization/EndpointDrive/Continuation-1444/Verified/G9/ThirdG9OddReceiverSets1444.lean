import ThirdG9OddNativePairHeads1328

namespace RectangularH3.ThirdG9
noncomputable section

theorem g9_odd_pair_receivers1444 {u v c : ℕ}
    (hc : c=u+1+v) (j : Fin (u/2)) :
    let P := g9OddPairAxis1300 (by omega : u<c) j false
    let Q := g9OddPairAxis1300 (by omega : u<c) j true
    let recv := g9OddNativeReceiverBin0857 hc
    g9LiteralBinReceivers0857 recv (recv P)={P,Q} := by
  classical
  dsimp only
  let P := g9OddPairAxis1300 (by omega : u<c) j false
  let Q := g9OddPairAxis1300 (by omega : u<c) j true
  let recv := g9OddNativeReceiverBin0857 hc
  have hj := j.isLt
  have hP : P.val=2*j.val := rfl
  have hQ : Q.val=2*j.val+1 := rfl
  ext x
  simp only [g9LiteralBinReceivers0857,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  rw [g9_odd_native_bin_eq0857 hc]
  constructor
  · rintro (⟨_,_,h⟩|⟨_,h⟩)
    · rw [hP] at h
      by_cases he : x.val=2*j.val
      · exact Or.inl (Fin.ext (he.trans hP.symm))
      · right
        apply Fin.ext
        rw [hQ]
        omega
    · exact Or.inl h
  · rintro (rfl|rfl)
    · left
      exact ⟨by rw [hP]; omega,by rw [hP]; omega,rfl⟩
    · left
      rw [hP,hQ]
      omega

theorem g9_odd_final_receivers1444 {u v c : ℕ}
    (hc : c=u+1+v) (hu : u%2=0) (P : Fin c) (hP : u≤P.val) :
    g9LiteralBinReceivers0857 (g9OddNativeReceiverBin0857 hc)
      (g9OddNativeReceiverBin0857 hc P)={P} := by
  classical
  ext x
  simp only [g9LiteralBinReceivers0857,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton]
  rw [g9_odd_native_bin_eq0857 hc]
  constructor
  · rintro (⟨hX,hU,hD⟩|⟨_,h⟩)
    · apply Fin.ext
      omega
    · exact h
  · intro hEq
    subst x
    by_cases h : u<P.val
    · exact Or.inr ⟨h,rfl⟩
    · exact Or.inl ⟨by omega,by omega,rfl⟩

theorem g9_odd_axis_paired1444 {u v c : ℕ}
    (hc : c=u+1+v) (hu : u%2=0) (x : Fin c) (hx : x.val<u) :
    ∃ j : Fin (u/2), x=g9OddPairAxis1300 (by omega : u<c) j false ∨
      x=g9OddPairAxis1300 (by omega : u<c) j true := by
  let j : Fin (u/2) := ⟨x.val/2,by omega⟩
  refine ⟨j,?_⟩
  by_cases h : x.val%2=0
  · left
    apply Fin.ext
    change x.val=2*(x.val/2)
    omega
  · right
    apply Fin.ext
    change x.val=2*(x.val/2)+1
    omega

end
end RectangularH3.ThirdG9
