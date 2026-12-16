import PacketReserve

/-!
# Disjoint-support packet overlays at one receiver

Unlike the primary-only reservation rule, this permits several packets
and donors in a single third slot. A slot may never receive two evaluations
from the same support. Counts are heterogeneous and every filler is drawn
injectively from unused labels, after reserving all actual supports.
-/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r s p k e : ℕ} {V : Type*} [Fintype V]

def load (loc : V → Fin e) (D : V → ℕ) (t : Fin e) : ℕ :=
  ∑ v : {v // loc v = t}, (D v.val + 1)

theorem load_total (loc : V → Fin e) (D : V → ℕ) :
    ∑ t, load loc D t = (∑ v, D v) + Fintype.card V := by
  unfold load
  rw [Fintype.sum_fiberwise loc (fun v => D v + 1),Finset.sum_add_distrib]
  simp

abbrev Spare (loc : V → Fin e) (D : V → ℕ) (k : ℕ) :=
  Σ t : Fin e, Fin (k - load loc D t)

theorem spare_count (loc : V → Fin e) (D : V → ℕ)
    (hcap : ∀ t, load loc D t ≤ k) :
    Fintype.card (Spare loc D k) + (∑ v, D v) + Fintype.card V = k*e := by
  rw [add_assoc,← load_total loc D,Fintype.card_sigma]
  simp only [Fintype.card_fin,← Finset.sum_add_distrib]
  have hh : ∀ t, k - load loc D t + load loc D t = k := fun t => Nat.sub_add_cancel (hcap t)
  simp [hh,mul_comm]

abbrev Used (loc : V → Fin e) (D : V → ℕ) (t : Fin e) :=
  Σ v : {v // loc v = t}, Fin (D v.val+1)

def pullLabel {D : V → ℕ} (loc : V → Fin e)
    (pick : ∀ v, Fin (D v+1) ↪ V) (t : Fin e) (w : Used loc D t) : V :=
  pick w.1.val w.2

omit [Fintype V] in
theorem pull_injective {D : V → ℕ} (loc : V → Fin e)
    (pick : ∀ v, Fin (D v+1) ↪ V)
    (hsep : ∀ v w, loc v = loc w → ∀ i j, pick v i = pick w j → v = w)
    (t : Fin e) : Function.Injective (pullLabel loc pick t) := by
  rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ h
  have he := hsep v w (hv.trans hw.symm) i j h
  subst w
  have he' := (pick v).injective (show pick v i = pick v j from h)
  subst j
  rfl

theorem overlay (L : Layout a r) (g : Fin a)
    (o : Fin s → Fin r) (u : Fin p → Fin r) (j : V → Fin r)
    (hinj : Function.Injective (Sum.elim o (Sum.elim u j)))
    (ho : ∀ i, L.owner (o i) = g)
    (hprev : ∀ v l, Allowed L b c g (.inl (u l),.inl (u v)))
    (D : V → ℕ) (loc : V → Fin e) (pick : ∀ v, Fin (D v+1) ↪ V)
    (hsep : ∀ v w, loc v = loc w → ∀ i i', pick v i = pick w i' → v = w)
    (hpacket : ∀ v i, Allowed L b c g (.inl (j (pick v i)),.inl (j v)))
    (hcap : ∀ t, load loc D t ≤ k)
    (hpos : 0 < c) (hw : b ≤ s+p) (hk : s+k = b) (he : s+p+e = c)
    (hr : s+p ≤ r) (hroom : k*e ≤ r-s-p + ∑ v, D v) :
    Nonempty (Placement L b c g) := by
  let P := Fin s ⊕ Fin p ⊕ V
  let source : P → Fin r := Sum.elim o (Sum.elim u j)
  let R := Fin s ⊕ Fin p ⊕ Fin e
  let f : R ≃ Fin c := Fintype.equivFinOfCardEq (by simp [R]; omega)
  let slot : P → Fin c := Sum.elim (fun i => f (.inl i))
    (Sum.elim (fun i => f (.inr (.inl i))) (fun i => f (.inr (.inr (loc i)))))
  let fs : Spare loc D k → Fin c := fun w => f (.inr (.inr w.1))
  have hroom' : Fintype.card P + Fintype.card (Spare loc D k) ≤ r := by
    have hn := spare_count loc D hcap
    simp only [P,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨extra,tag,hf,hfresh,htag,hwaste⟩ := tagged_completion source hinj hroom' slot fs hpos
  obtain ⟨oi,pi,di⟩ := Sum.elim_injective.mp hinj
  obtain ⟨ui,ji,_⟩ := Sum.elim_injective.mp pi
  apply Covered.placement (tag := tag)
  intro z
  obtain ⟨x,rfl⟩ := f.surjective z
  rcases x with i | v | t
  · exact Covered.own (ho i) (htag (.inl i))
  · have h : Function.Injective (Sum.elim o u) :=
      oi.sumElim ui (fun i l => di i (.inl l))
    apply Covered.many _ h (by simp; exact hw)
    rintro (i|l)
    · exact Visible.fixed (ho i)
    exact ⟨.inl (u v),hprev v l,htag (.inr (.inl v))⟩
  let w : Fin (k - load loc D t) → Fin r := fun i => extra ⟨t,i⟩
  have wi : Function.Injective w :=
    fun _ _ he => eq_of_heq (Sigma.mk.inj (hf he)).2
  let j' := j ∘ pullLabel loc pick t
  have ji' : Function.Injective j' := ji.comp (pull_injective loc pick hsep t)
  have jw : ∀ l i, j' l ≠ w i :=
    fun l i => hfresh (.inr (.inr (pullLabel loc pick t l))) ⟨t,i⟩
  have h : Function.Injective (Sum.elim o (Sum.elim j' w)) := by
    apply oi.sumElim (ji'.sumElim wi jw)
    rintro i (l|l)
    · exact di i (.inr (pullLabel loc pick t l))
    exact hfresh (.inl i) ⟨t,l⟩
  have hu : Fintype.card (Used loc D t) = load loc D t := by
    simp only [Used,Fintype.card_sigma,Fintype.card_fin,load]
  apply Covered.many _ h (by simp only [Fintype.card_sum,Fintype.card_fin,hu]; omega)
  rintro (i|⟨⟨v,hv⟩,l⟩|l)
  · exact Visible.fixed (ho i)
  · refine ⟨.inl (j v),hpacket v l,?_⟩
    change tag (j v) = f (.inr (.inr t))
    rw [← hv]
    exact htag (.inr (.inr v))
  exact Visible.free (hwaste ⟨t,l⟩)

end

#print axioms spare_count
#print axioms pull_injective
#print axioms overlay

end RectangularH3.Packet
