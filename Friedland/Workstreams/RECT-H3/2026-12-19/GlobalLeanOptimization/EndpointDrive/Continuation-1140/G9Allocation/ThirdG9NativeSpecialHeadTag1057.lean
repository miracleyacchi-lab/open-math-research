import ThirdG9NativeWideSpecialActualPay1057
import ThirdG9StepBSpecialStock0945

namespace RectangularH3.ThirdG9
noncomputable section

/-- A bijection on actual marks, with the special-owner head in its
original local order and the complement in its original chronology. -/
theorem g9_native_special_head_tag1057 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v) :
    let S := g9NativeSpecialRetained1057 hR hc
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    ∃ tag : Fin s ⊕ Fin S.card ≃ Fin R,
      (∀ i, tag (.inl i)=g9NativeSpecialLabel0945 hR i) ∧
      (∀ i, tag (.inr i)=(ord i).val) := by
  classical
  dsimp only
  let S := g9NativeSpecialRetained1057 hR hc
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  let own := g9NativePhysicalOwners0331 hR hc
  let P := g9NativeSpecialReceiver0922 hc
  let f : Fin s ⊕ Fin S.card → Fin R :=
    Sum.elim (g9NativeSpecialLabel0945 hR) (fun i => (ord i).val)
  have hBad (i : Fin S.card) : own (ord i).val≠P := (Finset.mem_filter.mp (ord i).property).2
  have hGood (i : Fin s) : own (g9NativeSpecialLabel0945 hR i)=P :=
    (g9_native_special_stock_label0945 hR hc i).1
  have hI : Function.Injective f := by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · change g9NativeSpecialLabel0945 hR i=g9NativeSpecialLabel0945 hR j at h
      exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj
        ((g9NativeMarkEquiv0331 u s v t R hR).injective h)))
    · exact (hBad j ((congrArg own h).symm.trans (hGood i))).elim
    · exact (hBad i ((congrArg own h).trans (hGood j))).elim
    · exact congrArg Sum.inr (ord.injective (Subtype.ext h))
  have hS : Function.Surjective f := by
    intro j
    by_cases hj : own j=P
    · let e := g9NativeMarkEquiv0331 u s v t R hR
      obtain ⟨j,rfl⟩ := e.surjective j
      rcases j with j|j|⟨d,j⟩
      · have h := congrArg Fin.val hj
        simp only [own,P,e,g9NativePhysicalOwners0331,Function.comp_apply,
          Equiv.symm_apply_apply,g9NativeOwner0331,g9NativeSpecialReceiver0922] at h
        have hl := j.isLt
        omega
      · exact ⟨.inl j,rfl⟩
      · have h := congrArg Fin.val hj
        simp only [own,P,e,g9NativePhysicalOwners0331,Function.comp_apply,
          Equiv.symm_apply_apply,g9NativeOwner0331,g9NativeSpecialReceiver0922] at h
        omega
    · have hMem : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      let i : S := ⟨j,hMem⟩
      exact ⟨.inr (ord.symm i),congrArg Subtype.val (ord.apply_symm_apply i)⟩
  exact ⟨Equiv.ofBijective f ⟨hI,hS⟩,fun _ => rfl,fun _ => rfl⟩

end
end RectangularH3.ThirdG9
