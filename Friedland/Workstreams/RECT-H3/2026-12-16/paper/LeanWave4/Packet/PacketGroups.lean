import PacketPrefix

/-!
# Support-local selectors in one full donor kernel

A donor may be broken into any number of packets. The full kernel still
belongs to the whole donor; the packet support is imposed only after
center separation. We retain the packet membership of every selected
middle index so disjointness can be checked before projection.
-/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r p m d : ℕ}

/-- If the packet around evaluation v has at least d+1 labels and a
common color g, extract d+1 distinct products in that same packet. -/
theorem group_rows (L : Layout a r) (g : Fin a) (j : Fin m → Fin r) (u : Fin p → Fin r)
    (hp : p ≤ b) (hj : Function.Injective (Sum.elim u j)) (v : Fin m)
    (ho : ∀ l, L.owner (j l) = L.owner (j v))
    (hf : ∀ l, L.dest (j l) = L.dest (j v))
    (hu : ∀ l, L.owner (u l) = L.dest (j v))
    (hm : m = (b-p) + d)
    (T : Finset (Fin m)) (ht : d < T.card)
    (he : ∀ l, l ∈ T ↔ L.center (j l) = L.center (j v))
    (hc : ∀ l ∈ T, L.color (j l) = g) :
    ∃ f : Fin (d+1) ↪ Fin m, ∀ i, f i ∈ T ∧
      Allowed L b c g (.inl (j (f i)),.inl (j v)) := by
  have hj' := (Sum.elim_injective.mp hj).2.1
  have hv : v ∈ T := (he v).mpr rfl
  have ht' : d ≤ (T.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
  obtain ⟨S,hS,hcard,hlo⟩ := ordered_subset (L.level ∘ j) (L.inj.comp hj') (T.erase v) d ht'
  have hv' : v ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  obtain ⟨e,he'⟩ := order_parts S hcard hm
  let R := insert v S
  have hR : R.card = d+1 := by unfold R; rw [Finset.card_insert_of_notMem hv',hcard]
  let f : Fin (d+1) ≃ (↥R) := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe,hR])).symm
  have hrows (l : Fin m) (hl : l ∈ R) : l ∈ T ∧
      Allowed L b c g (.inl (j l),.inl (j v)) := by
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact ⟨hv,Allowed.ordinary _ _⟩
    obtain ⟨t,rfl⟩ := (he' l).mpr hl
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp (hS hl)
    have hs : ∀ l, j l ≠ j v → L.center (j l) = L.center (j v) →
        L.level (j l) ≤ L.level (j (outPart e t)) → ∃ t', outPart e t' = l := by
      intro l hnv hl' hle
      refine (he' l).mpr (hlo _ hl l ?_ hle)
      exact Finset.mem_erase.mpr ⟨fun h => hnv (congrArg j h),(he l).mpr hl'⟩
    have hh := Allowed.plain (L:=L) (b:=b) (c:=c) (j v) j u hp hj ho hf hu e t
      (hj'.ne hne) ((he _).mp hmem) hs
    rw [hc _ hv,hc _ hmem,ite_self] at hh
    exact ⟨hmem,hh⟩
  exact ⟨⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩,
    fun i => hrows _ (f i).property⟩

end

#print axioms group_rows

end RectangularH3.Packet
