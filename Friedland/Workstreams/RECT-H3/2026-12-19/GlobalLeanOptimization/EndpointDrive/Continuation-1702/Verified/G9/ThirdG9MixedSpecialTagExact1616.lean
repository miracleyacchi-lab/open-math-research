import ThirdG9NativeSpecialHeadTag1057

namespace RectangularH3.ThirdG9
noncomputable section

/-- The full special head and the three actual marked labels exhaust
the missing labels of the mixed special retained book.
Slots 0/1/2 are respectively the opposite native owner mark, the actual
terminal mark and the actual moved penultimate mark. -/
theorem g9_mixed_special_three_tag_exact1616 {u s v t R c : ℕ}
    (hR : R=u+s+v*t) (hc : c=u+1+v)
    (β k i : Fin R)
    (hβk : β≠k) (hβi : β≠i) (hki : k≠i)
    (hβ : g9NativePhysicalOwners0331 hR hc β≠g9NativeSpecialReceiver0922 hc)
    (hk : g9NativePhysicalOwners0331 hR hc k≠g9NativeSpecialReceiver0922 hc)
    (hi : g9NativePhysicalOwners0331 hR hc i≠g9NativeSpecialReceiver0922 hc) :
    let own := g9NativePhysicalOwners0331 hR hc
    let P := g9NativeSpecialReceiver0922 hc
    let S := ((Finset.univ.filter (fun x => own x≠P)).erase β |>.erase k).erase i
    let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
    ∃ tag : Fin s ⊕ (Fin S.card ⊕ Fin 3) ≃ Fin R,
      (∀ j, tag (.inl j)=g9NativeSpecialLabel0945 hR j) ∧
      (∀ j, own (tag (.inl j))=P) ∧ (∀ j, tag (.inr (.inl j))=(ord j).val) ∧
      tag (.inr (.inr 0))=β ∧ tag (.inr (.inr 1))=k ∧ tag (.inr (.inr 2))=i ∧
      S.card=R-s-3 := by
  classical
  dsimp only
  let own := g9NativePhysicalOwners0331 hR hc
  let P := g9NativeSpecialReceiver0922 hc
  let B : Finset (Fin R) := Finset.univ.filter (fun x => own x≠P)
  let S := ((B.erase β).erase k).erase i
  let ord := g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) S
  obtain ⟨old,hOwn,hOrd⟩ := g9_native_special_head_tag1057 hR hc
  have hHead (j : Fin s) : own (old (.inl j))=P :=
    (congrArg own (hOwn j)).trans (g9_native_special_stock_label0945 hR hc j).1
  let mark : Fin 3 → Fin R := ![β,k,i]
  have hMark : Function.Injective mark := by
    intro e f h
    fin_cases e <;> fin_cases f <;> simp_all [mark]
  have hMarkOwn (e : Fin 3) : own (mark e)≠P := by
    fin_cases e <;> assumption
  have hOrdOwn (e : Fin S.card) : own (ord e).val≠P := by
    have he := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (ord e).property))
    exact (Finset.mem_filter.mp he).2
  have hMarkOut (e : Fin 3) : mark e∉S := by
    fin_cases e <;> simp [S,mark]
  let f : Fin s ⊕ (Fin S.card ⊕ Fin 3) → Fin R :=
    Sum.elim (fun j => old (.inl j)) (Sum.elim (fun e => (ord e).val) mark)
  have hInj : Function.Injective f := by
    rintro (j|(j|j)) (l|(l|l)) h
    · exact congrArg Sum.inl (Sum.inl.inj (old.injective h))
    · exact (hOrdOwn l ((congrArg own h).symm.trans (hHead j))).elim
    · exact (hMarkOwn l ((congrArg own h).symm.trans (hHead j))).elim
    · exact (hOrdOwn j ((congrArg own h).trans (hHead l))).elim
    · exact congrArg (fun n => Sum.inr (Sum.inl n)) (ord.injective (Subtype.ext h))
    · change (ord j).val = mark l at h
      exact (hMarkOut l (h ▸ (ord j).property)).elim
    · exact (hMarkOwn j ((congrArg own h).trans (hHead l))).elim
    · change mark j = (ord l).val at h
      exact (hMarkOut j (h.symm ▸ (ord l).property)).elim
    · exact congrArg (fun n => Sum.inr (Sum.inr n)) (hMark h)
  have hSurj : Function.Surjective f := by
    intro x
    obtain ⟨j,rfl⟩ := old.surjective x
    rcases j with j|j
    · exact ⟨.inl j,rfl⟩
    · let x := old (.inr j)
      by_cases hx0 : x=β
      · exact ⟨.inr (.inr 0),hx0.symm⟩
      by_cases hx1 : x=k
      · exact ⟨.inr (.inr 1),hx1.symm⟩
      by_cases hx2 : x=i
      · exact ⟨.inr (.inr 2),hx2.symm⟩
      have hx : x∈B := by
        dsimp [x]
        rw [hOrd]
        exact (g9RestrictedChronological0453 (g9NativeChronologicalKey0453 hR) B j).property
      let q : S := ⟨x,Finset.mem_erase.mpr ⟨hx2,Finset.mem_erase.mpr ⟨hx1,
        Finset.mem_erase.mpr ⟨hx0,hx⟩⟩⟩⟩
      exact ⟨.inr (.inl (ord.symm q)),congrArg Subtype.val (ord.apply_symm_apply q)⟩
  let tag := Equiv.ofBijective f ⟨hInj,hSurj⟩
  have hcard := Fintype.card_congr tag
  simp only [Fintype.card_sum,Fintype.card_fin] at hcard
  change s + (S.card + 3) = R at hcard
  have hS : S.card=R-s-3 := by omega
  exact ⟨tag,hOwn,hHead,fun _ => rfl,rfl,rfl,rfl,hS⟩

end
end RectangularH3.ThirdG9
