import PacketCover
import PacketPrefix

/-!
# An arithmetic receiver construction for a primary-only plain packet

Reserve every active donor label in a separate slot, count d derivatives
plus one ordinary product there, and complete exactly the missing middle
coordinates with fresh unused exterior labels. Arbitrary nonuniform
ownership is allowed. No bin assignment or local rank test is an input.
-/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r s p m k d t n : ℕ}

theorem reserve (L : Layout a r) (g : Fin a)
    (o : Fin s → Fin r) (u : Fin p → Fin r) (j : Fin m → Fin r)
    (hinj : Function.Injective (Sum.elim o (Sum.elim u j)))
    (ho : ∀ i, L.owner (o i) = g)
    (hprev : ∀ v l, Allowed L b c g (.inl (u l),.inl (u v)))
    (hpacket : ∀ v, ∃ S : Finset (Fin m), S.card = d+1 ∧
      ∀ l ∈ S, Allowed L b c g (.inl (j l),.inl (j v)))
    (hpos : 0 < c) (hw : b ≤ s+p) (hk : s+k = b)
    (hn : d+1+n = k) (ht : s+p+m+t = c)
    (hroom : s+p+m+m*n+t*k ≤ r) :
    Nonempty (Placement L b c g) := by
  let P := Fin s ⊕ Fin p ⊕ Fin m
  let V := Fin s ⊕ Fin p ⊕ Fin m ⊕ Fin t
  let W := (Fin m × Fin n) ⊕ (Fin t × Fin k)
  let source : P → Fin r := Sum.elim o (Sum.elim u j)
  let e : V ≃ Fin c := Fintype.equivFinOfCardEq (by simp [V]; omega)
  let slot : P → Fin c := Sum.elim (fun i => e (.inl i))
    (Sum.elim (fun i => e (.inr (.inl i))) (fun i => e (.inr (.inr (.inl i)))))
  let ws : W → Fin c := Sum.elim (fun x => e (.inr (.inr (.inl x.1))))
    (fun x => e (.inr (.inr (.inr x.1))))
  have hroom' : Fintype.card P + Fintype.card W ≤ r := by simp [P,W]; omega
  obtain ⟨f,tag,hf,hfresh,htag,hwaste⟩ := tagged_completion source hinj hroom' slot ws hpos
  obtain ⟨oi,pi,di⟩ := Sum.elim_injective.mp hinj
  obtain ⟨ui,ji,_⟩ := Sum.elim_injective.mp pi
  apply Covered.placement (tag := tag)
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  rcases x with i | v | v | v
  · exact Covered.own (ho i) (htag (.inl i))
  · have h : Function.Injective (Sum.elim o u) :=
      oi.sumElim ui (fun i l => di i (.inl l))
    apply Covered.many _ h (by simp; exact hw)
    rintro (i|l)
    · exact Visible.fixed (ho i)
    exact ⟨.inl (u v),hprev v l,htag (.inr (.inl v))⟩
  · obtain ⟨S,hS,hh⟩ := hpacket v
    let w : Fin n → Fin r := fun i => f (.inl (v,i))
    have wi : Function.Injective w := fun _ _ he => (Prod.mk.inj (Sum.inl.inj (hf he))).2
    let j' : (↥S) → Fin r := fun l => j l.val
    have ji' : Function.Injective j' := ji.comp Subtype.val_injective
    have jw : ∀ l i, j' l ≠ w i := fun l i => hfresh (.inr (.inr l.val)) (.inl (v,i))
    have h : Function.Injective (Sum.elim o (Sum.elim j' w)) := by
      apply oi.sumElim (ji'.sumElim wi jw)
      rintro i (l|l)
      · exact di i (.inr l.val)
      exact hfresh (.inl i) (.inl (v,l))
    apply Covered.many _ h (by simp [hS]; omega)
    rintro (i|l|l)
    · exact Visible.fixed (ho i)
    · exact ⟨.inl (j v),hh l.val l.property,htag (.inr (.inr v))⟩
    exact Visible.free (hwaste (.inl (v,l)))
  let w : Fin k → Fin r := fun i => f (.inr (v,i))
  have wi : Function.Injective w := fun _ _ he => (Prod.mk.inj (Sum.inr.inj (hf he))).2
  have h : Function.Injective (Sum.elim o w) :=
    oi.sumElim wi (fun i l => hfresh (.inl i) (.inr (v,l)))
  apply Covered.many _ h (by simp; omega)
  rintro (i|l)
  · exact Visible.fixed (ho i)
  exact Visible.free (hwaste (.inr (v,l)))

/-- All inequalities here are on integer counts. The ownership, center
and color predicates refer only to the discrete layout. -/
theorem primary_receiver (L : Layout a r) (g : Fin a)
    (o : Fin s → Fin r) (u : Fin p → Fin r) (j : Fin m → Fin r)
    (hinj : Function.Injective (Sum.elim o (Sum.elim u j)))
    (ho : ∀ i, L.owner (o i) = g)
    (hp : ∀ l v, L.owner (u l) = L.owner (u v))
    (hpf : ∀ l, L.dest (u l) = g)
    (hj : ∀ v l, L.owner (j l) = L.owner (j v))
    (hjf : ∀ v l, L.dest (j l) = L.dest (j v))
    (hu : ∀ v l, L.owner (u l) = L.dest (j v))
    (hc : ∀ l, L.color (j l) = g) (hd : ∀ v l, L.center (j l) = L.center (j v))
    (hpos : 0 < c) (hw : b ≤ s+p) (hp' : p < b)
    (hdm : m+p ≥ b) (hcap : s+(m+p-b)+1 ≤ b)
    (he : s+p+m ≤ c) (hroom : (b-s)*(c-s-p) ≤ r-s-p + m*(m+p-b))
    (hcount : s+p+m ≤ r) :
    Nonempty (Placement L b c g) := by
  let d := m+p-b
  have hm : m = (b-p)+d := by unfold d; omega
  have hdm' : d < m := by unfold d; omega
  have hprev (v l : Fin p) : Allowed L b c g (.inl (u l),.inl (u v)) := by
    have h := Allowed.full (L:=L) (b:=b) (c:=c) (u v) (u l) (hp l v)
      ((hpf l).trans (hpf v).symm)
    rw [hpf] at h
    exact h
  have hact := core_list (c:=c) L g j u hp'.le (Sum.elim_injective.mp hinj).2.1
    hj hjf hu hc hd hm hdm'
  let k := b-s
  let n := k-(d+1)
  let t := c-(s+p+m)
  have hk : s+k=b := by unfold k; omega
  have hn : d+1+n=k := by unfold n k d; omega
  have ht : s+p+m+t=c := by unfold t; omega
  have hr : s+p+m+m*n+t*k ≤ r := by
    have heq : c-s-p=m+t := by omega
    change k*(c-s-p) ≤ r-s-p + m*d at hroom
    rw [heq,mul_add, mul_comm k m, mul_comm k t] at hroom
    have hm' : m*k = m*d + m + m*n := by rw [← hn,mul_add,mul_add,mul_one]
    omega
  exact reserve L g o u j hinj ho hprev hact hpos hw hk hn ht hr

end

#print axioms reserve
#print axioms primary_receiver

end RectangularH3.Packet
