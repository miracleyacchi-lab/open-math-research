import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionCompactCarryAudit
import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionExactCostBridge
import ResearchVerification.Friedland.SquareH2.OddHeadScheduleIntegration

/-! Transport the already checked 495 compact arithmetic certificates
to the original schedule interfaces. No original finite schedule
library is imported. The odd endpoint still takes NormalizedOvermark
as an explicit premise. The even endpoint uses the retained actual
pair geometry. Staged source, awaiting strict verification. -/
namespace ResearchVerification.Friedland.SquareH2.CompactScheduleBridge

open scoped Nat BigOperators
open SquareWidthAnchors (BoundedSquare expected)
open CompactCarry (Code codes rows)

abbrev saved (i : Fin 495) : Code :=
  codes[i.val]?.getD ⟨0,0,0,0,0,0⟩

/-- The exact old final pair gate, on an arbitrary first-axis count.
Every other conjunct is identical to the already checked audit. -/
def OriginalPair {s : ℕ} (C : EvenCountSchedule.Counts s) (a m : ℕ)
    (i : Fin s) (Gin Gout H : ℕ) : Prop :=
  let k := EvenCountSchedule.marks C i
  let B := EvenCountSchedule.nextSize C i
  let r := expected a m
  let u := m-k
  let E := r-B-k
  k ≤ m ∧ B ≤ m ∧
    EvenCountSchedule.inBound C i Gin ∧ EvenCountSchedule.outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+EvenCountSchedule.incoming C i ≤ k*(2*m-2)+EvenCountSchedule.nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ EvenCountSchedule.closedCost k u Gin H E ∨
      EvenCountSchedule.exactCost k u Gin H E)

theorem pair_sound {s : ℕ} (C : EvenCountSchedule.Counts s) (a m : ℕ)
    (i : Fin s) (Gin Gout H : ℕ)
    (h : CompactCarryAudit.pairGate C a m i Gin Gout H) :
    OriginalPair C a m i Gin Gout H := by
  let k := EvenCountSchedule.marks C i
  let B := EvenCountSchedule.nextSize C i
  let r := expected a m
  let u := m-k
  let E := r-B-k
  change k ≤ m ∧ B ≤ m ∧
    EvenCountSchedule.inBound C i Gin ∧ EvenCountSchedule.outBound C i Gout ∧
    (u+Gin)^2-Gin ≤ E ∧
    2*(m*m-r)+EvenCountSchedule.incoming C i ≤ k*(2*m-2)+EvenCountSchedule.nextCarry C i ∧
    0 < H ∧ H ≤ m ∧ 2*Gout-1 ≤ H+1 ∧
    (H*(2*m-H) ≤ r-B ∨ (1≤Gin ∧ CompactCarryAudit.endpointTest k u Gin H E)) at h
  obtain ⟨hk,hB,hin,hout,hscalar,hcarry,hpos,hHm,hneed,hgate⟩ := h
  refine ⟨hk,hB,hin,hout,hscalar,hcarry,hpos,hHm,hneed,?_⟩
  rcases hgate with hamb|⟨hG,hend⟩
  · exact Or.inl hamb
  · right
    right
    have hku : k+u=m := by dsimp [u]; omega
    exact ExactCostBridge.exactCost_of_endpointTest k u Gin H E hG (by omega) hend

/-- For every even code the actual old numeric test follows. -/
theorem even_of_check (w : Code) (he : w.a%2=0)
    (h : CompactCarryAudit.Check w) : BoundedSquare w.a w.m := by
  let s := w.a/2
  let rs := rows w
  let C := EvenCountSchedule.counts s rs
  have ha : 2*s=w.a := by dsimp [s]; omega
  have hw : 8≤w.a := h.1
  have hm : w.a≤w.m := h.2.1
  have hr : (∑ i : Fin s,EvenCountSchedule.marks C i)=expected (2*s) w.m := by
    rw [ha]
    exact h.2.2.1
  have hn (i : Fin s) : EvenCountSchedule.numeric C w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i) := by
    have hi : ¬(w.a%2=1 ∧ i.val=0) := by omega
    have H := h.2.2.2 i
    dsimp only at H
    rw [if_neg hi] at H
    have J := pair_sound C w.a w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i) H
    change OriginalPair C (2*s) w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i)
    rw [ha]
    exact J
  rw [←ha]
  exact EvenCountSchedule.bounded_of_rows s w.m rs (by omega) (by omega) hr hn

/-- No triple geometry is needed to turn a checked odd code into the
original Valid proposition. In particular no new conditions on
actual point labels or group sizes are assumed. -/
theorem odd_valid_of_check (w : Code) (ho : w.a%2=1)
    (h : CompactCarryAudit.Check w) (hs : 0<w.a/2) :
    OddCountSchedule.Valid (w.a/2) w.m hs (rows w) := by
  let s := w.a/2
  let rs := rows w
  let C := EvenCountSchedule.counts s rs
  have ha : 2*s+1=w.a := by dsimp [s]; omega
  refine ⟨?_,?_,?_⟩
  · change (∑ i : Fin s,EvenCountSchedule.marks C i)=expected (2*s+1) w.m
    rw [ha]
    exact h.2.2.1
  · let i : Fin s := ⟨0,hs⟩
    have H := h.2.2.2 i
    have hi : w.a%2=1 ∧ i.val=0 := ⟨ho,rfl⟩
    dsimp only at H
    rw [if_pos hi] at H
    change CompactCarryAudit.headGate C (2*s+1) w.m i
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i)
    rw [ha]
    exact H
  · intro i hi
    have H := h.2.2.2 i
    have hnot : ¬(w.a%2=1 ∧ i.val=0) := by omega
    dsimp only at H
    rw [if_neg hnot] at H
    have J := pair_sound C w.a w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i) H
    change OriginalPair C (2*s+1) w.m i
      (EvenCountSchedule.parameter s 6 rs i)
      (EvenCountSchedule.parameter s 7 rs i)
      (EvenCountSchedule.parameter s 8 rs i)
    rw [ha]
    exact J

theorem odd_of_check (hT : OddHeadScheduleIntegration.NormalizedOvermark)
    (w : Code) (ho : w.a%2=1) (h : CompactCarryAudit.Check w) :
    BoundedSquare w.a w.m := by
  let s := w.a/2
  have hw : 8≤w.a := h.1
  have hm : w.a≤w.m := h.2.1
  have hs : 0<s := by dsimp [s]; omega
  have ha : 2*s+1=w.a := by dsimp [s]; omega
  have hv := odd_valid_of_check w ho h hs
  rw [←ha]
  exact OddHeadScheduleIntegration.bounded_of_valid hT s w.m hs
    (by omega) (by omega) (rows w) hv

/-- All archived even cases, with actual three-arm bounded witnesses. -/
theorem even_saved (i : Fin 495) (he : (saved i).a%2=0) :
    BoundedSquare (saved i).a (saved i).m :=
  even_of_check (saved i) he (CompactCarryAudit.all_codes i)

/-- The already verified 495-case arithmetic database has now a
single geometric interface, conditional only on the original triple
overmark input in the odd branch. Not the whole official H2. -/
theorem saved_of_overmark (hT : OddHeadScheduleIntegration.NormalizedOvermark)
    (i : Fin 495) : BoundedSquare (saved i).a (saved i).m := by
  have H : CompactCarryAudit.Check (saved i) := CompactCarryAudit.all_codes i
  by_cases he : (saved i).a%2=0
  · exact even_of_check _ he H
  · exact odd_of_check hT _ (by omega) H

#print axioms pair_sound
#print axioms even_of_check
#print axioms odd_valid_of_check
#print axioms even_saved
#print axioms saved_of_overmark

end ResearchVerification.Friedland.SquareH2.CompactScheduleBridge
