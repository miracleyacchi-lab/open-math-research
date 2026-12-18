import PlainGeometry151

/-! One of the seven published plain residuals.  Each row contains the
receiver (or no receiver) and the predecessor of the packet's length.
The list is the same collection of packets as the pinned arithmetic
replay, with the unused labels separately made singleton packets. -/
namespace RectangularH3.SmallWide.PlainPilot151
open RectangularH3.SmallWide.Plain151 RectangularH3.SmallWide.Near134
open RectangularH3.EarlyTransport46
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev M := owners 19 65 87
abbrev d := degree 19 65 87
abbrev R := expected 19 65 87
abbrev rot := finRotate 19

def row (i : Fin 19) : Array (Option (Fin 19) × ℕ) :=
  match i.val with
  | 0 => #[(some 15,2), (some 2,1), (some 4,1), (some 6,1), (some 10,1), (some 12,1), (some 14,1), (some 16,1), (some 18,1), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0), (none,0)]
  | 1 => #[(some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2), (some 3,2)]
  | 2 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,3)]
  | 3 => #[(some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2), (some 5,2)]
  | 4 => #[(some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,2), (some 7,3)]
  | 5 => #[(some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2), (some 9,2)]
  | 6 => #[(some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,2), (some 11,3)]
  | 7 => #[(some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2), (some 13,2)]
  | 8 => #[(some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,2), (some 15,3)]
  | 9 => #[(some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2), (some 17,2)]
  | 10 => #[(some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,2), (some 0,3)]
  | 11 => #[(some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,2), (some 14,3), (some 16,2), (some 16,4)]
  | 12 => #[(some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,2), (some 18,3), (some 2,2), (some 2,2), (some 2,2)]
  | 13 => #[(some 16,2), (some 16,2), (some 16,2), (some 16,2), (some 16,4), (some 4,2), (some 4,2), (some 4,2), (some 4,2), (some 4,3)]
  | 14 => #[(some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,2), (some 6,3), (some 8,2), (some 8,2), (some 8,2)]
  | 15 => #[(some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,2), (some 10,3), (some 12,2), (some 12,4)]
  | 16 => #[(some 1,2), (some 1,2), (some 1,2), (some 1,2), (some 1,4), (some 12,2), (some 12,2), (some 12,2), (some 12,2), (some 12,4)]
  | 17 => #[(some 0,2), (some 2,2), (some 2,2), (some 2,2), (some 2,2), (some 2,3), (some 8,2), (some 8,2), (some 8,2), (some 8,4)]
  | 18 => #[(some 4,2), (some 4,2), (some 4,2), (some 3,2), (some 5,2), (some 8,2), (some 9,2), (some 13,2), (some 17,2), (some 7,2), (some 11,3)]
  | _ => #[]

abbrev P (i : Fin 19) := Fin (row i).size

def pd (i : Fin 19) (p : P i) : ℕ := ((row i)[p.val]'p.isLt).2
def tg (p : Packet P) : Option (Fin 19) := ((row p.1)[p.2.val]'p.2.isLt).1

/-- List-mode numerical reflection avoids dependent Finset search in the kernel. -/
def packetOK (i : Fin 19) (p : P i) : Bool :=
  match tg ⟨i,p⟩ with
  | none => true
  | some g =>
    decide (d i≤pd i p ∧ i≠g ∧ rot i≠g ∧ pd i p+1≤e (c:=87) (M:=M) rot g)

def massOK (i : Fin 19) : Bool :=
  decide ((List.ofFn (fun p : P i => pd i p+1)).sum = M i)

theorem ownerChecks (i : Fin 19) : (massOK i &&
    (List.finRange (row i).size).all (packetOK i)) = true := by
  fin_cases i <;> decide +kernel

theorem mass (i : Fin 19) : ∑ p : P i, (pd i p+1) = M i := by
  have h := ownerChecks i
  simp only [Bool.and_eq_true] at h
  have hm := h.1
  simpa only [massOK,decide_eq_true_eq,List.sum_ofFn] using hm

private theorem checked_packet (g : Fin 19) (p : Recv P tg g) :
    d p.val.1≤predAt P pd p.val ∧ p.val.1≠g ∧ rot p.val.1≠g ∧
      len P pd p.val≤e (c:=87) (M:=M) rot g := by
  rcases p with ⟨⟨i,p⟩,ht⟩
  have h := ownerChecks i
  simp only [Bool.and_eq_true] at h
  have hp := List.all_eq_true.mp h.2 p (List.mem_finRange p)
  change tg ⟨i,p⟩ = some g at ht
  simpa only [packetOK, ht, decide_eq_true_eq] using hp

theorem wide (g : Fin 19) (p : Recv P tg g) : d p.val.1≤predAt P pd p.val :=
  (checked_packet g p).1

theorem outside (g : Fin 19) (p : Recv P tg g) : p.val.1≠g ∧ rot p.val.1≠g :=
  ⟨(checked_packet g p).2.1,(checked_packet g p).2.2.1⟩

theorem room (g : Fin 19) (p : Recv P tg g) : len P pd p.val≤e (c:=87) (M:=M) rot g :=
  (checked_packet g p).2.2.2

theorem hH : ∀ i, d i+1≤3 := by decide +kernel

def sumAt (g : Fin 19) (f : Fin 19 → ℕ) : ℕ :=
  (List.ofFn fun i =>
    (List.ofFn fun p : P i => if tg ⟨i,p⟩=some g then (pd i p+1)*f i else 0).sum).sum

theorem sumAt_eq (g : Fin 19) (f : Fin 19 → ℕ) :
    (∑ p : Recv P tg g, len P pd p.val*f p.val.1) = sumAt g f := by
  have hs : (Finset.univ : Finset (Recv P tg g)) =
      (Finset.univ : Finset (Packet P)).subtype (fun p => tg p = some g) := by
    ext
    simp
  calc
    _ = ∑ p ∈ (Finset.univ : Finset (Packet P)) with tg p = some g, len P pd p*f p.1 := by
      rw [hs]
      exact Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ : Finset (Packet P)))
        (p:=fun p => tg p=some g) (fun p : Packet P => len P pd p*f p.1)
    _ = sumAt g f := by
      rw [Finset.sum_filter,Fintype.sum_sigma]
      simp only [sumAt,List.sum_ofFn]

def upperOK (g : Fin 19) : Bool := decide (
    sumAt g (fun i => d i+1) + e (c:=87) (M:=M) rot g*3≤e (c:=87) (M:=M) rot g*(65-M g))

def lowerOK (g : Fin 19) : Bool := decide (
    e (c:=87) (M:=M) rot g*(65-M g)≤N (r:=R) (M:=M) rot g+sumAt g d)

theorem receiverChecks (g : Fin 19) : (upperOK g && lowerOK g) = true := by
  fin_cases g <;> decide +kernel

theorem upper (g : Fin 19) :
    (∑ p : Recv P tg g, len P pd p.val*(d p.val.1+1)) +
      e (c:=87) (M:=M) rot g*3 ≤ e (c:=87) (M:=M) rot g*(65-M g) := by
  rw [sumAt_eq g (fun i => d i+1)]
  have h := receiverChecks g
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

theorem lower (g : Fin 19) :
    e (c:=87) (M:=M) rot g*(65-M g) ≤
      N (r:=R) (M:=M) rot g+(∑ p : Recv P tg g, len P pd p.val*d p.val.1) := by
  rw [sumAt_eq g d]
  have h := receiverChecks g
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true h.2

theorem grid_plain_19_65_87 : GridSpan 19 65 87 (expected 19 65 87) := by
  obtain ⟨bm,ct,full⟩ := near_head_bounds (a:=19) (b:=65) (c:=87) (by decide) (by decide)
    (by decide) (by decide)
  have htot : ∑ i, M i=R := balanced_owner_total100 (by decide)
  let roster : (Σ i, Fin (M i)) ≃ Fin R := Fintype.equivOfCardEq (by
    simpa [Fintype.card_sigma] using htot)
  exact grid_of_plain_packets P pd tg rot roster mass (rotate_no_fix100 (by decide)) bm ct full
    (by decide +kernel) wide outside room 3 hH upper lower

#print axioms grid_plain_19_65_87
end RectangularH3.SmallWide.PlainPilot151
