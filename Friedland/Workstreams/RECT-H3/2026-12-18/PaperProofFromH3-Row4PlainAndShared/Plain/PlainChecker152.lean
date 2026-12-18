import PlainGeometry151

/-! Bounded scalar replay for any typed plain-packet table.
The certified algorithm checks fixed row counts and capacities,
not subspace ranks, and uses no native proof axiom. -/
namespace RectangularH3.SmallWide.PlainChecker152
open RectangularH3.SmallWide.Plain151 RectangularH3.SmallWide.Near134
open RectangularH3.EarlyTransport46
open scoped BigOperators

abbrev RowData (a : ℕ) := Fin a → Array (Option (Fin a) × ℕ)

variable {a b c : ℕ} (row : RowData a)
abbrev P (i : Fin a) := Fin (row i).size

def pd (i : Fin a) (p : P row i) : ℕ := ((row i)[p.val]'p.isLt).2
def tg (p : Packet (P row)) : Option (Fin a) := ((row p.1)[p.2.val]'p.2.isLt).1

abbrev M := owners a b c
abbrev d := degree a b c
abbrev R := expected a b c
abbrev rot := finRotate a

def packetOK (b c : ℕ) (i : Fin a) (p : P row i) : Bool :=
  match tg row ⟨i,p⟩ with
  | none => true
  | some g =>
    decide (degree a b c i≤pd row i p ∧ i≠g ∧ finRotate a i≠g ∧
      pd row i p+1≤e (c:=c) (M:=owners a b c) (finRotate a) g)

def massOK (b c : ℕ) (i : Fin a) : Bool :=
  decide ((List.ofFn (fun p : P row i => pd row i p+1)).sum = owners a b c i)

def ownerOK (b c H : ℕ) (i : Fin a) : Bool :=
  massOK row b c i && decide (degree a b c i+1≤H) &&
    (List.finRange (row i).size).all (packetOK row b c i)

theorem mass_of (H : ℕ) (ho : ∀ i, ownerOK row b c H i = true) (i : Fin a) :
    ∑ p : P row i, (pd row i p+1) = owners a b c i := by
  have h := ho i
  simp only [ownerOK,Bool.and_eq_true] at h
  simpa only [massOK,decide_eq_true_eq,List.sum_ofFn] using h.1.1

theorem level_of (H : ℕ) (ho : ∀ i, ownerOK row b c H i = true) (i : Fin a) :
    degree a b c i+1≤H := by
  have h := ho i
  simp only [ownerOK,Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

theorem packet_of (H : ℕ) (ho : ∀ i, ownerOK row b c H i = true)
    (g : Fin a) (p : Recv (P row) (tg row) g) :
    degree a b c p.val.1≤predAt (P row) (pd row) p.val ∧ p.val.1≠g ∧
       finRotate a p.val.1≠g ∧ len (P row) (pd row) p.val≤e (c:=c) (M:=owners a b c) (finRotate a) g := by
  rcases p with ⟨⟨i,p⟩,ht⟩
  have h := ho i
  simp only [ownerOK,Bool.and_eq_true] at h
  have hp := List.all_eq_true.mp h.2 p (List.mem_finRange p)
  change tg row ⟨i,p⟩ = some g at ht
  simpa only [packetOK,ht,decide_eq_true_eq] using hp

def sumAt (g : Fin a) (f : Fin a → ℕ) : ℕ :=
  (List.ofFn fun i =>
    (List.ofFn fun p : P row i => if tg row ⟨i,p⟩=some g then (pd row i p+1)*f i else 0).sum).sum

theorem sumAt_eq (g : Fin a) (f : Fin a → ℕ) :
    (∑ p : Recv (P row) (tg row) g, len (P row) (pd row) p.val*f p.val.1) = sumAt row g f := by
  have hs : (Finset.univ : Finset (Recv (P row) (tg row) g)) =
      (Finset.univ : Finset (Packet (P row))).subtype (fun p => tg row p = some g) := by
    ext
    simp
  calc
    _ = ∑ p ∈ (Finset.univ : Finset (Packet (P row))) with tg row p = some g,
        len (P row) (pd row) p*f p.1 := by
      rw [hs]
      exact Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ : Finset (Packet (P row))))
        (p:=fun p => tg row p=some g) (fun p : Packet (P row) => len (P row) (pd row) p*f p.1)
    _ = sumAt row g f := by
      rw [Finset.sum_filter,Fintype.sum_sigma]
      simp only [sumAt,List.sum_ofFn]

def upperOK (b c H : ℕ) (g : Fin a) : Bool := decide (
    sumAt row g (fun i => degree a b c i+1) + e (c:=c) (M:=owners a b c) (finRotate a) g*H ≤
      e (c:=c) (M:=owners a b c) (finRotate a) g*(b-owners a b c g))

def lowerOK (b c : ℕ) (g : Fin a) : Bool := decide (
    e (c:=c) (M:=owners a b c) (finRotate a) g*(b-owners a b c g) ≤
      N (r:=expected a b c) (M:=owners a b c) (finRotate a) g+sumAt row g (degree a b c))

def receiverOK (b c H : ℕ) (g : Fin a) : Bool :=
  upperOK row b c H g && lowerOK row b c g

theorem upper_of (H : ℕ) (hr : ∀ g, receiverOK row b c H g = true) (g : Fin a) :
    (∑ p : Recv (P row) (tg row) g, len (P row) (pd row) p.val*(degree a b c p.val.1+1)) +
      e (c:=c) (M:=owners a b c) (finRotate a) g*H ≤
        e (c:=c) (M:=owners a b c) (finRotate a) g*(b-owners a b c g) := by
  rw [sumAt_eq row g (fun i => degree a b c i+1)]
  have h := hr g
  simp only [receiverOK,Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

theorem lower_of (H : ℕ) (hr : ∀ g, receiverOK row b c H g = true) (g : Fin a) :
    e (c:=c) (M:=owners a b c) (finRotate a) g*(b-owners a b c g) ≤
      N (r:=expected a b c) (M:=owners a b c) (finRotate a) g +
        (∑ p : Recv (P row) (tg row) g, len (P row) (pd row) p.val*degree a b c p.val.1) := by
  rw [sumAt_eq row g (degree a b c)]
  have h := hr g
  simp only [receiverOK,Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

/-- Compile the discharged arithmetic decisions all the way to the
original simultaneous integer-grid witness. -/
theorem grid_of_plain_decisions (ha : 12≤a) (hb : 65≤b)
    (hlo : a+b-2+5≤c) (hhi : c+6≤2*(a+b-2)) (H : ℕ)
    (ho : ∀ i, ownerOK row b c H i = true) (hr : ∀ g, receiverOK row b c H g = true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨bm,ct,full⟩ := near_head_bounds ha hb hlo hhi
  have ha0 : 0<a := by omega
  have htot : ∑ i, owners a b c i=expected a b c := balanced_owner_total100 ha0
  let roster : (Σ i, Fin (owners a b c i)) ≃ Fin (expected a b c) :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_sigma] using htot)
  have bal (i : Fin a) : b-owners a b c (finRotate a i)+degree a b c i=owners a b c i := by
    have hi := full (finRotate a i)
    rw [(finRotate a).symm_apply_apply] at hi
    have hm := bm (finRotate a i)
    change b-owners a b c (finRotate a i) +
      (owners a b c i+owners a b c (finRotate a i)-b)=owners a b c i
    omega
  exact grid_of_plain_packets (P row) (pd row) (tg row) (finRotate a) roster (mass_of row H ho)
    (rotate_no_fix100 (by omega)) bm ct full bal
    (fun g p => (packet_of row H ho g p).1)
    (fun g p => ⟨(packet_of row H ho g p).2.1,(packet_of row H ho g p).2.2.1⟩)
    (fun g p => (packet_of row H ho g p).2.2.2)
    H (level_of row H ho) (upper_of row H hr) (lower_of row H hr)

#print axioms grid_of_plain_decisions
end RectangularH3.SmallWide.PlainChecker152
