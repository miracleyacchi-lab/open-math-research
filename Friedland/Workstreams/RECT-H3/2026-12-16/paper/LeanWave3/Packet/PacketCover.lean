import PacketPlacement

/-! Bin filling in terms of available label sets. One common tag list per
receiver is built by extending an injection, without assigning an exterior
ordinary label twice. -/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ} {L : Layout a r} {g : Fin a} {tag : Fin r → Fin c} {k : Fin c}

def Visible (L : Layout a r) (b : ℕ) (g : Fin a) (tag : Fin r → Fin c)
    (k : Fin c) (x : Fin r ⊕ Fin b) : Prop :=
  ∃ q, Allowed L b c g (x,q) ∧ Sum.elim tag id q = k

def Covered (L : Layout a r) (b : ℕ) (g : Fin a) (tag : Fin r → Fin c) (k : Fin c) : Prop :=
  (∀ j, Visible L b g tag k (.inr j)) ∨
    ∃ σ : Fin b ↪ Fin r, ∀ j, Visible L b g tag k (.inl (σ j))

theorem Covered.placement (h : ∀ k, Covered L b g tag k) :
    Nonempty (Placement L b c g) := by
  have he (k : Fin c) : ∃ f : Fin b → Fin r ⊕ Fin b,
      ((∀ j, f j = .inr j) ∨ (∃ σ : Fin b ↪ Fin r, ∀ j, f j = .inl (σ j))) ∧
      ∀ j, Visible L b g tag k (f j) := by
    rcases h k with h | ⟨σ,h⟩
    · exact ⟨Sum.inr,.inl fun _ => rfl,h⟩
    exact ⟨fun j => .inl (σ j),.inr ⟨σ,fun _ => rfl⟩,h⟩
  choose f hf hv using he
  unfold Visible at hv
  choose q hq ht using hv
  exact ⟨⟨tag,fun k j => (f k j,q k j),hq,ht,hf⟩⟩

theorem Covered.many {I : Type*} [Fintype I]
    (s : I → Fin r) (hs : Function.Injective s) (hc : b ≤ Fintype.card I)
    (hv : ∀ i, Visible L b g tag k (.inl (s i))) :
    Covered L b g tag k := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin b) ≤ Fintype.card I by rwa [Fintype.card_fin])
  exact .inr ⟨⟨s ∘ f,hs.comp f.injective⟩,fun j => hv (f j)⟩

theorem Visible.fixed {l : Fin r} (hl : L.owner l = g) :
    Visible L b g tag k (.inl l) := by
  subst g
  exact ⟨.inr k,Allowed.third l k,rfl⟩

theorem Visible.free {l : Fin r} (hl : tag l = k) :
    Visible L b g tag k (.inl l) := ⟨.inl l,Allowed.ordinary _ _,hl⟩

theorem Covered.own {l : Fin r} (hl : L.owner l = g) (ht : tag l = k) :
    Covered L b g tag k := by
  subst g
  exact .inl fun j => ⟨.inl l,Allowed.middle l j,ht⟩

theorem fresh_labels {S T : Type*} [Fintype S] [Fintype T]
    (u : S → Fin r) (hc : Fintype.card S + Fintype.card T ≤ r) :
    ∃ f : T → Fin r, Function.Injective f ∧ ∀ i t, u i ≠ f t := by
  classical
  have hn : Fintype.card T ≤ Fintype.card {l // l ∉ Set.range u} := by
    rw [Fintype.card_subtype_compl (fun l => l ∈ Set.range u),Fintype.card_fin]
    have h := Fintype.card_range_le u
    change Fintype.card T ≤ r - Fintype.card (↥(Set.range u))
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨fun t => (e t).val,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  exact fun i t h => (e t).property ⟨i,h⟩

theorem tagged_completion {S T : Type*} [Fintype S] [Fintype T]
    (u : S → Fin r) (hu : Function.Injective u) (hc : Fintype.card S + Fintype.card T ≤ r)
    (target : S → Fin c) (fill : T → Fin c) (hpos : 0 < c) :
    ∃ f : T → Fin r, ∃ tag : Fin r → Fin c, Function.Injective f ∧
      (∀ i t, u i ≠ f t) ∧ (∀ i, tag (u i) = target i) ∧ ∀ t, tag (f t) = fill t := by
  obtain ⟨f,hf,he⟩ := fresh_labels u hc
  let t := Sum.elim target fill
  let z : Fin r → Fin c := fun _ => ⟨0,hpos⟩
  let p := Sum.elim u f
  have hp : Function.Injective p := hu.sumElim hf he
  exact ⟨f,Function.extend p t z,hf,he,
    fun i => hp.extend_apply t z (.inl i),fun i => hp.extend_apply t z (.inr i)⟩

end

#print axioms Covered.placement
#print axioms tagged_completion

end RectangularH3.Packet
