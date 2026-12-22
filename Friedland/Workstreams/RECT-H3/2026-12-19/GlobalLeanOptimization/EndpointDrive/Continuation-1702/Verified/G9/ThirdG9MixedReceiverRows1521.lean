import ThirdG9OddReceiverSets1444

namespace RectangularH3.ThirdG9

/-- The actual index of the final ordinary singleton before the special
recipient; odd-u means it shares the special row bin, not a new extra bin. -/
theorem g9_mixed_receiver_rows1521 {u v c : ℕ}
    (hc : c=u+1+v) (hu : u%2=1) :
    let P := g9NativeSpecialReceiver0922 hc
    let Q := g9NativeSingletonReceiver0922 hc (⟨u-1,by omega⟩ : Fin u)
    let recv := g9OddNativeReceiverBin0857 hc
    P≠Q ∧ recv P=recv Q ∧ g9LiteralBinReceivers0857 recv (recv P)={P,Q} := by
  classical
  dsimp only
  let P := g9NativeSpecialReceiver0922 hc
  let Q := g9NativeSingletonReceiver0922 hc (⟨u-1,by omega⟩ : Fin u)
  let recv := g9OddNativeReceiverBin0857 hc
  have hP : P.val=u := rfl
  have hQ : Q.val=u-1 := rfl
  have hne : P≠Q := by intro h; have hE := congrArg Fin.val h; rw [hP,hQ] at hE; omega
  have hR : recv P=recv Q := by
    apply (g9_odd_native_bin_eq0857 hc P Q).mpr
    left
    rw [hP,hQ]
    omega
  refine ⟨hne,hR,?_⟩
  ext x
  simp only [g9LiteralBinReceivers0857,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_insert,Finset.mem_singleton]
  rw [g9_odd_native_bin_eq0857 hc]
  constructor
  · rintro (⟨hX,_,h⟩|⟨_,h⟩)
    · rw [hP] at h
      by_cases hX' : x.val=u
      · exact Or.inl (Fin.ext (hX'.trans hP.symm))
      · right
        apply Fin.ext
        rw [hQ]
        omega
    · exact Or.inl h
  · rintro (h|h)
    · subst x
      left
      rw [hP]
      omega
    · subst x
      left
      rw [hP,hQ]
      omega

end RectangularH3.ThirdG9
