import PacketReserve

open scoped BigOperators
namespace RectangularH3.Packet
noncomputable section
variable {a b c r s p m k t : ℕ}

/-- Variable per-evaluation derivative loads, reserving distinct slots for
all incoming labels.  No approximation of the selected physical rows. -/
theorem reserve_variable (L : Layout a r) (g : Fin a)
    (o : Fin s → Fin r) (u : Fin p → Fin r) (j : Fin m → Fin r)
    (hinj : Function.Injective (Sum.elim o (Sum.elim u j)))
    (ho : ∀ i, L.owner (o i) = g)
    (hprev : ∀ v l, Allowed L b c g (.inl (u l),.inl (u v)))
    (n : Fin m → ℕ)
    (hpacket : ∀ v, ∃ S : Finset (Fin m), S.card + n v = k ∧
      ∀ l ∈ S, Allowed L b c g (.inl (j l),.inl (j v)))
    (hpos : 0 < c) (hw : b ≤ s+p) (hk : s+k = b)
    (ht : s+p+m+t = c)
    (hroom : s+p+m+(∑ v, n v)+t*k ≤ r) :
    Nonempty (Placement L b c g) := by
  let P := Fin s ⊕ Fin p ⊕ Fin m
  let V := Fin s ⊕ Fin p ⊕ Fin m ⊕ Fin t
  let W := (Σ v : Fin m, Fin (n v)) ⊕ (Fin t × Fin k)
  let source : P → Fin r := Sum.elim o (Sum.elim u j)
  let e : V ≃ Fin c := Fintype.equivFinOfCardEq (by simp [V]; omega)
  let slot : P → Fin c := Sum.elim (fun i => e (.inl i))
    (Sum.elim (fun i => e (.inr (.inl i))) (fun i => e (.inr (.inr (.inl i)))))
  let ws : W → Fin c := Sum.elim (fun x => e (.inr (.inr (.inl x.1))))
    (fun x => e (.inr (.inr (.inr x.1))))
  have hroom' : Fintype.card P + Fintype.card W ≤ r := by
    simp only [P,W,Fintype.card_sum,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod]
    omega
  obtain ⟨f,tag,hf,hfresh,htag,hwaste⟩ := tagged_completion source hinj hroom' slot ws hpos
  obtain ⟨oi,pi,di⟩ := Sum.elim_injective.mp hinj
  obtain ⟨ui,ji,_⟩ := Sum.elim_injective.mp pi
  apply Covered.placement (tag := tag)
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rcases x with i | v | v | v
  · exact Covered.own (ho i) (htag (.inl i))
  · have h : Function.Injective (Sum.elim o u) := oi.sumElim ui (fun i l => di i (.inl l))
    apply Covered.many _ h (by simp; exact hw)
    rintro (i|l)
    · exact Visible.fixed (ho i)
    exact ⟨.inl (u v),hprev v l,htag (.inr (.inl v))⟩
  · obtain ⟨S,hS,hh⟩ := hpacket v
    let w : Fin (n v) → Fin r := fun i => f (.inl ⟨v,i⟩)
    have wi : Function.Injective w := fun _ _ he => eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hf he))).2
    let j' : (↥S) → Fin r := fun l => j l.val
    have ji' : Function.Injective j' := ji.comp Subtype.val_injective
    have jw : ∀ l i, j' l ≠ w i := fun l i => hfresh (.inr (.inr l.val)) (.inl ⟨v,i⟩)
    have h : Function.Injective (Sum.elim o (Sum.elim j' w)) := by
      apply oi.sumElim (ji'.sumElim wi jw)
      rintro i (l|l)
      · exact di i (.inr l.val)
      exact hfresh (.inl i) (.inl ⟨v,l⟩)
    apply Covered.many _ h (by simp; omega)
    rintro (i|l|l)
    · exact Visible.fixed (ho i)
    · exact ⟨.inl (j v),hh l.val l.property,htag (.inr (.inr v))⟩
    exact Visible.free (hwaste (.inl ⟨v,l⟩))
  let w : Fin k → Fin r := fun i => f (.inr (v,i))
  have wi : Function.Injective w := fun _ _ he => (Prod.mk.inj (Sum.inr.inj (hf he))).2
  have h : Function.Injective (Sum.elim o w) :=
    oi.sumElim wi (fun i l => hfresh (.inl i) (.inr (v,l)))
  apply Covered.many _ h (by simp; omega)
  rintro (i|l)
  · exact Visible.fixed (ho i)
  exact Visible.free (hwaste (.inr (v,l)))

#print axioms reserve_variable
end
end RectangularH3.Packet
