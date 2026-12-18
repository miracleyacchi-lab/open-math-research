import NearScan134

/-! Actual plain packets using the checked common-motion/receiver geometry. -/
namespace RectangularH3.SmallWide.Plain151
open RectangularH3.SmallWide.Near131 RectangularH3.SmallWide.Near132
open RectangularH3.SmallWide.Near133 RectangularH3.SmallWide.Near134
open RectangularH3.EarlyTransport46 RectangularH3.Packet
open scoped BigOperators
noncomputable section

variable {a b c r : ℕ} {M d : Fin a → ℕ}
variable (P : Fin a → Type) [∀ i, Fintype (P i)]
variable (pred : ∀ i, P i → ℕ) (target : (Σ i, P i) → Option (Fin a))

abbrev Packet := Σ i, P i
abbrev Recv (g : Fin a) := {p : Packet P // target p=some g}
abbrev predAt (p : Packet P) := pred p.1 p.2
abbrev len (p : Packet P) := predAt P pred p+1

def ownerLabels (mass : ∀ i, ∑ p, (pred i p+1) = M i) (i : Fin a) :
    (Σ p : P i, Fin (pred i p+1)) ≃ Fin (M i) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sigma,mass])

def rawPlain (mass : ∀ i, ∑ p, (pred i p+1) = M i) (roster : (Σ i, Fin (M i)) ≃ Fin r) :
    (Σ p : Packet P, Fin (len P pred p)) ≃ Fin r :=
  (Equiv.sigmaAssoc (fun i p => Fin (pred i p+1))).trans
    ((Equiv.sigmaCongrRight (ownerLabels P pred mass)).trans roster)

@[simp] theorem rawPlain_apply (mass : ∀ i, ∑ p, (pred i p+1) = M i)
    (roster : (Σ i, Fin (M i)) ≃ Fin r) (p : Packet P) (v : Fin (len P pred p)) :
    rawPlain P pred mass roster ⟨p,v⟩ =
      cyclicPivotLabel97 roster p.1 (ownerLabels P pred mass p.1 ⟨p.2,v⟩) := rfl

def plainLabels (mass : ∀ i, ∑ p, (pred i p+1) = M i)
    (roster : (Σ i, Fin (M i)) ≃ Fin r) (g : Fin a) :
    (Σ p : Recv P target g, Fin (len P pred p.val)) ↪ Fin r :=
  (Function.Embedding.sigmaMap ⟨Subtype.val,Subtype.val_injective⟩
    (fun _ => Function.Embedding.refl _)).trans (rawPlain P pred mass roster).toEmbedding

def plainInk (u : Σ p : Packet P, Fin (len P pred p)) : Fin a → ℂ :=
  (target u.1).elim 0 axis

def plainMiddle {g : Fin a} (wide : ∀ p : Recv P target g, d p.val.1≤predAt P pred p.val)
    (p : Recv P target g) (v : Fin (len P pred p.val)) : Finset (Fin (len P pred p.val)) :=
  physicalMiddle (wide p) Finset.univ v

theorem physicalMiddle_all_count {q k : ℕ} (hk : k≤q) (v : Fin (q+1)) :
    (physicalMiddle hk Finset.univ v).card = 1+k := by
  rw [physical_middle_count]
  simp [selected]

def design_plain (next : Equiv.Perm (Fin a)) (g : Fin a)
    (mass : ∀ i, ∑ p, (pred i p+1) = M i)
    (roster : (Σ i, Fin (M i)) ≃ Fin r)
    (wide : ∀ p : Recv P target g, d p.val.1≤predAt P pred p.val)
    (outside : ∀ p : Recv P target g, p.val.1≠g ∧ next p.val.1≠g)
    (bal : ∀ i, b-M (next i)+d i=M i)
    (L : Layout (Recv P target g) (fun p => len P pred p.val) r (e (c:=c) (M:=M) next g))
    (hlabel : L.label = plainLabels P pred target mass roster g)
    (hmiddle : L.middle = plainMiddle P pred target wide) :
    ReceiverDesign (b:=b) roster next (Recv P target g) (fun p => predAt P pred p.val)
      g L (commonCenter (rawPlain P pred mass roster)) (commonOrder (rawPlain P pred mass roster))
      (commonInk (rawPlain P pred mass roster) (plainInk P pred target)) := by
  let raw := rawPlain P pred mass roster
  have he (p : Recv P target g) (v : Fin (len P pred p.val)) :
      L.label ⟨p,v⟩ = raw ⟨p.val,v⟩ := by rw [hlabel]; rfl
  refine {
    donor := fun p => p.val.1
    depth := fun p => d p.val.1
    packet := fun p => ((Function.Embedding.sigmaMk p.val.2).trans
      (ownerLabels P pred mass p.val.1).toEmbedding)
    outside := outside
    match_label := fun p v => (he p v).trans (rawPlain_apply P pred mass roster p.val v)
    width := wide
    balance := fun p => bal p.val.1
    sameCenter := ?_
    distinctCenters := ?_
    increasing := ?_
    actual := ?_
    color := ?_ }
  · intro p v w
    rw [he,he,commonCenter_on,commonCenter_on]
  · intro p l v h
    rw [he] at h
    obtain ⟨u,hu⟩ := sameCenter_member raw p.val v _ h
    change rawPlain P pred mass roster ⟨p.val,u⟩ = _ at hu
    rw [rawPlain_apply] at hu
    exact ⟨u,(cyclicPivotLabel97 roster p.val.1).injective hu⟩
  · intro p u v h
    change commonOrder raw (L.label ⟨p,u⟩) < commonOrder raw (L.label ⟨p,v⟩)
    rw [he,he]
    exact commonOrder_packet raw p.val h
  · intro p v j hj hn
    rw [hmiddle] at hj
    exact (physical_choice_and_color _ _ _ _ hj hn).1
  · intro p v j hj hn t ht
    rw [he,commonInk_on]
    change (target p.val).elim 0 axis = axis g
    rw [p.property]
    rfl

/-- The only checked data are packet lengths, targets and scalar load
and derivative totals. All actual marked rows are shared across receivers. -/
theorem grid_of_plain_packets
    (next : Equiv.Perm (Fin a)) (roster : (Σ i, Fin (M i)) ≃ Fin r)
    (mass : ∀ i, ∑ p, (pred i p+1) = M i)
    (noFix : ∀ i, next i ≠ i)
    (bm : ∀ i, M i ≤ b) (ct : ∀ i, M i+M (next.symm i)≤c)
    (full : ∀ i, b≤M i+M (next.symm i))
    (bal : ∀ i, b-M (next i)+d i=M i)
    (wide : ∀ g (p : Recv P target g), d p.val.1≤predAt P pred p.val)
    (outside : ∀ g (p : Recv P target g), p.val.1≠g ∧ next p.val.1≠g)
    (room : ∀ g (p : Recv P target g), len P pred p.val≤e (c:=c) (M:=M) next g)
    (H : ℕ)
    (hH : ∀ i, d i+1≤H)
    (upper : ∀ g : Fin a,
      (∑ p : Recv P target g, len P pred p.val*(d p.val.1+1)) +
        e (c:=c) (M:=M) next g*H ≤ e (c:=c) (M:=M) next g*(b-M g))
    (lower : ∀ g : Fin a,
      e (c:=c) (M:=M) next g*(b-M g) ≤
        N (r:=r) (M:=M) next g+(∑ p : Recv P target g, len P pred p.val*d p.val.1)) :
    GridSpan a b c r := by
  classical
  let raw := rawPlain P pred mass roster
  let Q := Recv P target
  have layouts (g : Fin a) : ∃ L : Layout (Q g) (fun p => len P pred p.val) r (e (c:=c) (M:=M) next g),
      L.label = plainLabels P pred target mass roster g ∧ L.middle = plainMiddle P pred target (wide g) ∧
        ∀ h, L.load h ≤ b-M g := by
    apply build_finite_receiver_seats _ _ _ (room g) (fun p v =>
      (physical_middle_bound (wide g p) Finset.univ v).trans (hH p.val.1))
    simp only [physicalMiddle_all_count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,Nat.add_comm 1]
    exact upper g
  choose L hl hm hc using layouts
  refine grid_of_receiver_design roster next noFix bm ct full Q (fun _ p => predAt P pred p.val)
    L hc ?_ (commonCenter raw) (commonOrder raw) (commonOrder_injective raw)
    (commonInk raw (plainInk P pred target)) ?_
  · intro g
    apply layout_mass_of_derivative_counts (L g) (N (r:=r) (M:=M) next g) (b-M g)
      (fun p _ => d p.val.1)
    · intro p v
      rw [hm]
      exact physicalMiddle_all_count (wide g p) v
    · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using lower g
  · intro g
    exact design_plain P pred target next g mass roster (wide g) (outside g) bal (L g) (hl g) (hm g)

#print axioms grid_of_plain_packets
end
end RectangularH3.SmallWide.Plain151
