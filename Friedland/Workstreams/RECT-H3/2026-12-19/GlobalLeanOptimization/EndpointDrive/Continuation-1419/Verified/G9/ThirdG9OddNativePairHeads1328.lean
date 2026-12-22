import ThirdG9OddPairMasks1300
import ThirdG9StepBOddGlobal1012

namespace RectangularH3.ThirdG9
noncomputable section

/-- The two original ordinary axis labels, in the consecutive native pair. -/
def g9OddNativePairHeadIndex1328 {u : ℕ} (j : Fin (u/2)) (s : Bool) : Fin u :=
  ⟨2*j.val+(if s then 1 else 0),by have := j.isLt; split <;> omega⟩

theorem g9_odd_native_pair_axes1328 {u v c : ℕ}
    (hc : c=u+1+v) (j : Fin (u/2)) :
    let p := g9OddNativePairHeadIndex1328 j false
    let q := g9OddNativePairHeadIndex1328 j true
    let P := g9NativeSingletonReceiver0922 hc p
    let Q := g9NativeSingletonReceiver0922 hc q
    P=g9OddPairAxis1300 (by omega : u<c) j false ∧
      Q=g9OddPairAxis1300 (by omega : u<c) j true ∧ P≠Q ∧
      g9OddNativeReceiverBin0857 hc P=g9OddNativeReceiverBin0857 hc Q := by
  dsimp only
  refine ⟨rfl,rfl,?_,?_⟩
  · intro hh
    have h := congrArg Fin.val hh
    change 2*j.val=2*j.val+1 at h
    omega
  · apply (g9_odd_native_bin_eq0857 hc _ _).mpr
    left
    have hj := j.isLt
    change 2*j.val≤u ∧ 2*j.val+1≤u ∧ (2*j.val)/2=(2*j.val+1)/2
    omega

theorem g9_odd_native_pair_head_marks1328 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (j : Fin (u/2)) :
    let own := g9NativePhysicalOwners0331 hR hc
    let p := g9OddNativePairHeadIndex1328 j false
    let q := g9OddNativePairHeadIndex1328 j true
    let e := g9NativeMarkEquiv0331 u s v t R hR
    own (e (.inl p))=g9NativeSingletonReceiver0922 hc p ∧
      own (e (.inl q))=g9NativeSingletonReceiver0922 hc q := by
  dsimp only
  let e := g9NativeMarkEquiv0331 u s v t R hR
  have h (p : Fin u) : g9NativePhysicalOwners0331 hR hc (e (.inl p))=
      g9NativeSingletonReceiver0922 hc p := by
    change g9NativeOwner0331 hc (e.symm (e (.inl p)))=_
    rw [Equiv.symm_apply_apply]
    rfl
  exact ⟨h _,h _⟩

/-- Each original singleton axis has exactly its native mark. -/
theorem g9_odd_native_unique_head1352 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (p : Fin u) (x : Fin R)
    (h : g9NativePhysicalOwners0331 hR hc x = g9NativeSingletonReceiver0922 hc p) :
    x = g9NativeMarkEquiv0331 u s v t R hR (.inl p) := by
  let e := g9NativeMarkEquiv0331 u s v t R hR
  obtain ⟨j,rfl⟩ := e.surjective x
  change g9NativeOwner0331 hc (e.symm (e j)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  have hh := congrArg Fin.val h
  rcases j with q|q|⟨d,q⟩
  · change q.val=p.val at hh
    exact congrArg (fun q : Fin u => e (.inl q)) (Fin.ext hh)
  · change u=p.val at hh
    omega
  · change u+1+d.val=p.val at hh
    omega

end
end RectangularH3.ThirdG9
