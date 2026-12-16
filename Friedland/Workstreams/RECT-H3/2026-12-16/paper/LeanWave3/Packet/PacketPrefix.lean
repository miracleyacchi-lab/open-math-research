import PacketPlacement

/-! Construct the ordered d-selector and its complete list of d+1
distinct products at one evaluation. No choice of coordinates is an input. -/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r m p d t : ℕ}

theorem ordered_subset {I : Type*} [DecidableEq I] (f : I → ℕ) (hf : Function.Injective f)
    (A : Finset I) (n : ℕ) (hn : n ≤ A.card) :
    ∃ S : Finset I, S ⊆ A ∧ S.card = n ∧
      ∀ x ∈ S, ∀ y ∈ A, f y ≤ f x → y ∈ S := by
  induction n with
  | zero => exact ⟨∅,Finset.empty_subset _,Finset.card_empty,by simp⟩
  | succ n ih =>
    obtain ⟨S,hS,hc,hlo⟩ := ih (by omega)
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image (A \ S) f
      (Finset.sdiff_nonempty_of_card_lt_card (by omega : S.card < A.card))
    obtain ⟨hA,hx'⟩ := Finset.mem_sdiff.mp hx
    refine ⟨insert x S,Finset.insert_subset hA hS,by rw [Finset.card_insert_of_notMem hx',hc],?_⟩
    intro z hz y hy hle
    rcases Finset.mem_insert.mp hz with rfl | hz
    · by_cases h : y ∈ S
      · exact Finset.mem_insert_of_mem h
      exact Finset.mem_insert.mpr (.inl (hf (le_antisymm hle (hmin y (Finset.mem_sdiff.mpr ⟨hy,h⟩)))))
    exact Finset.mem_insert_of_mem (hlo z hz y hy hle)

theorem order_parts (A : Finset (Fin m)) (hA : A.card = d) (hm : m = t + d) :
    ∃ e : Fin t ⊕ Fin d ≃ Fin m, ∀ l, (∃ u, outPart e u = l) ↔ l ∈ A := by
  let A' := fun i => i ∈ A
  have ha : Fintype.card {i // A' i} = d := by
    change Fintype.card (↥A) = d
    rw [Fintype.card_coe,hA]
  have hb : Fintype.card {i // ¬ A' i} = t := by
    rw [Fintype.card_subtype_compl A',ha,Fintype.card_fin]
    omega
  let f := (Fintype.equivFinOfCardEq ha).symm
  let g := (Fintype.equivFinOfCardEq hb).symm
  let e := ((Equiv.sumCongr g f).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl A')
  have ho (u : Fin d) : outPart e u = (f u).val := rfl
  refine ⟨e,fun l => ⟨?_,?_⟩⟩
  · rintro ⟨u,rfl⟩
    rw [ho]; exact (f u).property
  intro hl
  obtain ⟨u,hu⟩ := f.surjective ⟨l,hl⟩
  exact ⟨u,(ho u).trans (congrArg Subtype.val hu)⟩

/-- For a core with a single color g, obtain its own ordinary product
plus d distinct, genuine crossed products. -/
theorem core_list (L : Layout a r) (g : Fin a) (j : Fin m → Fin r) (u : Fin p → Fin r)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim u j))
    (ho : ∀ v l, L.owner (j l) = L.owner (j v))
    (hf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hc : ∀ l, L.color (j l) = g) (hd : ∀ v l, L.center (j l) = L.center (j v))
    (hm : m = (b-p) + d) (hdm : d < m) (v : Fin m) :
    ∃ S : Finset (Fin m), S.card = d+1 ∧
      ∀ l ∈ S, Allowed L b c g (.inl (j l),.inl (j v)) := by
  have hj' := (Sum.elim_injective.mp hj).2.1
  let T := Finset.univ.erase v
  have ht : d ≤ T.card := by
    rw [show T = _ from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,hS,hcard,hlo⟩ := ordered_subset (L.level ∘ j) (L.inj.comp hj') T d ht
  have hv : v ∉ S := fun hv => (Finset.mem_erase.mp (hS hv)).1 rfl
  obtain ⟨e,he⟩ := order_parts S hcard hm
  refine ⟨insert v S,by rw [Finset.card_insert_of_notMem hv,hcard],?_⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact Allowed.ordinary _ _
  obtain ⟨t,rfl⟩ := (he l).mpr hl
  have hne : j (outPart e t) ≠ j v :=
    hj'.ne (Finset.mem_erase.mp (hS hl)).1
  have hs : ∀ l, j l ≠ j v → L.center (j l) = L.center (j v) →
      L.level (j l) ≤ L.level (j (outPart e t)) → ∃ t', outPart e t' = l := by
    intro l hnv _ hle
    refine (he l).mpr (hlo _ hl l ?_ hle)
    exact Finset.mem_erase.mpr ⟨fun h => hnv (congrArg j h),Finset.mem_univ l⟩
  have hh := Allowed.plain (L := L) (b := b) (c := c) (j v) j u hp hj (ho v) (hf v) (hu v)
    e t hne (hd v _) hs
  simpa only [hc,ite_self] using hh

end

#print axioms order_parts
#print axioms core_list

end RectangularH3.Packet
