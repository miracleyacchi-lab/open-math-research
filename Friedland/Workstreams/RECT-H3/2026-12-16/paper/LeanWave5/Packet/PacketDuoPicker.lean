import PacketDuoRows

/-!
# Recover the exact row lists in a common receiver

For a late secondary evaluation, one ordinary row and the t early
crosses are selected. Crucially no row from an unrelated donor is
counted as another member of this selector.
-/
namespace RectangularH3.Packet.Duo

noncomputable section

variable {t u n d m a b c r e : ℕ} {L : Layout a r} {g : Fin a}

abbrev late (i : Fin u) : Index t u n := .inl (.inl i)
abbrev mono (i : Fin n) : Index t u n := .inl (.inr i)
abbrev early (i : Fin t) : Index t u n := .inr (.inl i)
abbrev tail (i : Fin u) : Index t u n := .inr (.inr i)
abbrev secondary (i : Right t u) : Index t u n := .inr i

def side : Index t u n → Bool := Sum.elim (fun _ => false) (fun _ => true)

structure Available (L : Layout a r) (b c d : ℕ) (g : Fin a)
    (j : Index t u n → Fin r) : Prop where
  lateRows : ∀ i l, ProductRow L b c g (j (late l)) (j (late i))
  monoRows : ∀ i, ∃ f : Fin (d+1) ↪ Fin n, ∀ k,
    ProductRow L b c g (j (mono (f k))) (j (mono i))
  earlyRows : ∀ i l, ProductRow L b c g (j (secondary l)) (j (early i))
  tailRows : ∀ i l, ProductRow L b c g (j (early l)) (j (tail i))

theorem selector {j : Index t u n → Fin r} (h : Available L b c d g j)
    (hu : 0 < u) (hd : t+u=d+1) (v : Index t u n) :
    ∃ f : Fin (cost d v+1) ↪ Index t u n, ∀ i, side (f i) = side v ∧
      ProductRow L b c g (j (f i)) (j v) := by
  rcases v with (v|v)|(v|v)
  · let e : Fin u ≃ Fin (u-1+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_fin]; omega)
    let k : Fin (u-1+1) → Index t u n := fun i => late (e.symm i)
    have hk : Function.Injective k := fun _ _ he => e.symm.injective (Sum.inl.inj (Sum.inl.inj he))
    exact ⟨⟨k,hk⟩,fun i => ⟨rfl,h.lateRows v (e.symm i)⟩⟩
  · obtain ⟨f,hf⟩ := h.monoRows v
    let k : Fin (d+1) → Index t u n := fun i => mono (f i)
    have hk : Function.Injective k := fun _ _ he => f.injective (Sum.inr.inj (Sum.inl.inj he))
    exact ⟨⟨k,hk⟩,fun i => ⟨rfl,hf i⟩⟩
  · let e : Right t u ≃ Fin (d+1) := Fintype.equivFinOfCardEq
      (by simp only [Right,Fintype.card_sum,Fintype.card_fin,hd])
    let k : Fin (d+1) → Index t u n := fun i => secondary (e.symm i)
    have hk : Function.Injective k := fun _ _ he => e.symm.injective (Sum.inr.inj he)
    exact ⟨⟨k,hk⟩,fun i => ⟨rfl,h.earlyRows v (e.symm i)⟩⟩
  let e : Option (Fin t) ≃ Fin (t+1) := Fintype.equivFinOfCardEq (by simp)
  let k : Option (Fin t) → Index t u n
    | none => tail v
    | some i => early i
  have hk : Function.Injective k := by
    rintro (_|i) (_|l) h' <;> simp [k,early,tail] at h' ⊢; assumption
  have hr (x : Option (Fin t)) : side (k x) = side (tail v : Index t u n) ∧
      ProductRow L b c g (j (k x)) (j (tail v)) := by
    rcases x with _|i
    · exact ⟨rfl,Allowed.ordinary _ _⟩
    exact ⟨rfl,h.tailRows v i⟩
  exact ⟨⟨k ∘ e.symm,hk.comp e.symm.injective⟩,fun i => hr (e.symm i)⟩

theorem separate (h : t ≤ u) (h' : u ≤ n) (he : u+n ≤ e)
    {v w : Index t u n} (hl : slot h h' he v = slot h h' he w)
    (hs : side v = side w) : v = w := by
  rcases v with v|v <;> rcases w with w|w
  · exact congrArg Sum.inl (offset_inj (le_refl u) he hl)
  · cases hs
  · cases hs
  exact congrArg Sum.inr (offset_inj h (by omega : u+u ≤ e) hl)

end
#print axioms selector
#print axioms separate
end RectangularH3.Packet.Duo
