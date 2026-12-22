import ThirdG9NormalizedNativeBin1034

namespace RectangularH3.ThirdG9
noncomputable section

/-- Every normalized selected crossing is still its original selected
directed column after deleting the special marks. To use the transposed
Q coordinates, flip the normalization direction, not the physical one. -/
theorem g9_odd_retained_selector1328 {R c : ℕ} (own : Fin R → Fin c)
    (key : Equiv.Perm (Fin R)) (S chosen : Finset (Fin R)) (p : Fin c)
    (target : Fin R → Finset (Fin c)) (hCh : ∀ i∈chosen, target i={p})
    (f : Bool) (tag : Fin S.card → Fin R)
    (hTag : ∀ j, tag j = (g9RestrictedChronological0453 key S j).val) :
    let pick := fun i : Fin R => if i∈chosen then some p else none
    let E := G9NormalizedNativeBin1034 own key S pick p
    let l : E → Fin S.card := g9NormalizedNativeL1034
    let k : E → Fin S.card := g9NormalizedNativeK1034
    let d : E → Bool := fun e => if f then !e.val.2 else e.val.2
    ∀ e : E,
      let phys := g9_native_weighted_pick1034 own key e.val
      phys.earlier=tag (l e) ∧ phys.later=tag (k e) ∧
      phys.reverse=(if f then !d e else d e) ∧ target phys.earlier={p} := by
  dsimp only
  intro e
  let ord := g9RestrictedChronological0453 key S
  let X : S := ⟨e.val.1.val.1,e.property.1⟩
  let Y : S := ⟨e.val.1.val.2,e.property.2.1⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [hTag]
    exact (congrArg Subtype.val (ord.apply_symm_apply X)).symm
  · rw [hTag]
    exact (congrArg Subtype.val (ord.apply_symm_apply Y)).symm
  · cases f <;> simp [g9_native_weighted_pick1034]
  · apply hCh
    change e.val.1.val.1∈chosen
    have h := e.property.2.2
    change (if e.val.1.val.1∈chosen then some p else none)=some p at h
    by_contra hn
    simp [hn] at h

end
end RectangularH3.ThirdG9
