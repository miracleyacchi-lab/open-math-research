import ThirdG9NativeSpecialHeadTag1057

namespace RectangularH3.ThirdG9
noncomputable section

/-- The actual native ordinary receiver owns one mark; its complement is
read in the original chronology, not a post hoc label permutation. -/
theorem g9_native_ordinary_head_tag1207 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) (p : Fin u) :
    let own := g9NativePhysicalOwners0331 hR hc
    let P := g9NativeSingletonReceiver0922 hc p
    let S := Finset.univ.filter (fun i => own i≠P)
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    ∃ tag : Fin 1 ⊕ Fin S.card ≃ Fin R,
      (∀ i, own (tag (.inl i))=P) ∧ (∀ i, tag (.inr i)=(ord i).val) := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let P := g9NativeSingletonReceiver0922 hc p
  let S := Finset.univ.filter (fun i => own i≠P)
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let e := g9NativeMarkEquiv0331 u s v t R hR
  let head := e (.inl p)
  let f : Fin 1 ⊕ Fin S.card → Fin R := Sum.elim (fun _ => head) (fun i => (ord i).val)
  have hGood : own head=P := by
    change g9NativeOwner0331 hc (e.symm (e (.inl p)))=P
    rw [Equiv.symm_apply_apply]
    rfl
  have hBad (i : Fin S.card) : own (ord i).val≠P := (Finset.mem_filter.mp (ord i).property).2
  have hHead (j : Fin R) (hj : own j=P) : j=head := by
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases j with a|a|⟨d,a⟩
    · have he := congrArg Fin.val hj
      change (g9NativeOwner0331 hc (e.symm (e (.inl a)))).val=p.val at he
      rw [Equiv.symm_apply_apply] at he
      have hh : a=p := Fin.ext he
      subst a
      rfl
    · have he := congrArg Fin.val hj
      change (g9NativeOwner0331 hc (e.symm (e (.inr (.inl a))))).val=p.val at he
      rw [Equiv.symm_apply_apply] at he
      change u=p.val at he
      omega
    · have he := congrArg Fin.val hj
      change (g9NativeOwner0331 hc (e.symm (e (.inr (.inr (d,a)))))).val=p.val at he
      rw [Equiv.symm_apply_apply] at he
      change u+1+d.val=p.val at he
      omega
  have hI : Function.Injective f := by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact (hBad j ((congrArg own h).symm.trans hGood)).elim
    · exact (hBad i ((congrArg own h).trans hGood)).elim
    · exact congrArg Sum.inr (ord.injective (Subtype.ext h))
  have hS : Function.Surjective f := by
    intro j
    by_cases hj : own j=P
    · exact ⟨.inl 0,(hHead j hj).symm⟩
    · let i : S := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact ⟨.inr (ord.symm i),congrArg Subtype.val (ord.apply_symm_apply i)⟩
  exact ⟨Equiv.ofBijective f ⟨hI,hS⟩,fun _ => hGood,fun _ => rfl⟩

end
end RectangularH3.ThirdG9
