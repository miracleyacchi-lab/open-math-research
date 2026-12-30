import FAGuard2039
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
namespace RectangularH3.DotFiniteNarrow2039
open Reduction980
set_option Elab.async false
abbrev PFA : Scope := box1160 done1275 (box1160 done1161 pendingFA)
abbrev PFB : Scope := box1160 done1275 (box1160 done1161 pendingFB)

/-- Reuse the exact older Box193 predicate, not a replacement guard. -/
theorem box193_mono {B A : Scope} (sub : ∀ {a b r : ℕ}, B a b r → A a b r)
    (proofA : Box193 A) : Box193 B := by
  intro a b r raw
  exact proofA a b r (sub raw)

/-- The actual literal guards are passed unchanged to a complex SpanAt proof. -/
theorem box193_of_guardedSpan (B : Scope)
    (h : ∀ a b r : ℕ, B a b r → literalFiniteWindow0031 a b r → Q193 a b r →
      (Nat.gcd a r ≤ 2 → ¬mixedCollisionShortHit1225 a b (smallRankHigh0225 a b r)) →
      ¬rosterOneMarkedHit0031 a b (smallRankHigh0225 a b r) →
      ¬rosterEitherMarkedHit1007 a b (smallRankHigh0225 a b r) →
      ¬rosterAnyMarkLongHit1019 a b (smallRankHigh0225 a b r) →
      SpanAt a b (smallRankHigh0225 a b r)) : Box193 B := by
  intro a b r raw w q mixed one either any
  have sp := h a b r raw w q mixed one either any
  obtain ⟨ha,ab,hr,rb,interval,_,_,_⟩ := w
  have er := (direct_rank_top_window0711 ha ab hr rb interval).2
  let c := smallRankHigh0225 a b r
  change SpanAt a b c at sp
  change expected a b c = r at er
  change GridSpan a b c r
  rw [← er]
  exact grid_of_complex sp

/-- Exact current finite scope, no weakening or approximate enumeration. -/
theorem finite1275_type : finite1275 = (Box193 PFA ∧ Box193 PFB) := rfl

theorem FA_of_old (h : Box193 (beyond Unified109.finiteA)) : Box193 PFA :=
  box193_mono (B := PFA) (A := beyond Unified109.finiteA) (fun {_a _b _r} q => q.1.1.1) h

theorem FB_of_old (h : Box193 (beyond (Charge101.unmetBox Unified93.fb))) : Box193 PFB :=
  box193_mono (B := PFB) (A := beyond (Charge101.unmetBox Unified93.fb)) (fun {_a _b _r} q => q.1.1.1) h

theorem finite1275_intro (fa : Box193 PFA) (fb : Box193 PFB) : finite1275 := ⟨fa,fb⟩

/-- The exact FA lead's arithmetic lemma is uniform for every a≥13, a≤b,
    E>3b. Therefore the done1275 cut is inactive on ANY such actual Box193
    window. This is an equivalence of Box193 obligations, not a global
    equality of the scope predicates outside the literal window. -/
theorem box193_done1275_inert (B : Scope)
    (amin : ∀ {a b r : ℕ}, B a b r → 13≤a) :
    Box193 (box1160 done1275 B) ↔ Box193 B := by
  constructor
  · intro g a b r p w
    have ha0 := amin p
    have ww := w
    obtain ⟨ha,ab,hr,rb,interval,_,_,high⟩ := ww
    have eq := (direct_rank_top_window0711 ha ab hr rb interval).2
    have hi : 3*b < deficit a b (smallRankHigh0225 a b r) := by
      unfold deficit
      rw [eq]
      omega
    exact g a b r ⟨p,fa_not_done2039 ha0 ab hi⟩ w
  · intro g a b r p
    exact g a b r p.1

theorem FA_pre1275_iff : Box193 PFA ↔ Box193 (box1160 done1161 pendingFA) := by
  apply box193_done1275_inert
  intro a b r p
  have cap := widthA1118 p.1.1
  rcases cap with h|h <;> omega

theorem FB_pre1275_iff : Box193 PFB ↔ Box193 (box1160 done1161 pendingFB) := by
  apply box193_done1275_inert
  intro a b r p
  have cap := widthB1118 p.1.1
  rcases cap with h|h <;> omega

/-- No extra U2 geometry hypotheses are needed for this high-window equivalence. -/
theorem finite1275_iff_previous : finite1275 ↔ finite1160 done1161 :=
  and_congr FA_pre1275_iff FB_pre1275_iff

/-- Optional only when the three actual broad Finite1118 paper inputs have
    been proved. FAGuard2039 imports BoxAA1275, which imports Finite1118 transitively. -/
theorem finite1275_of_pay (pa : payA1118) (up : payTop1118) (down : payMid1118) : finite1275 :=
  ⟨budget1118 pa up down PFA (fun {_a _b _r} h => widthA1118 h.1.1.1),
   budget1118 pa up down PFB (fun {_a _b _r} h => widthB1118 h.1.1.1)⟩

#print axioms box193_mono
#print axioms box193_of_guardedSpan
#print axioms finite1275_type
#print axioms FA_of_old
#print axioms FB_of_old
#print axioms finite1275_intro
#print axioms box193_done1275_inert
#print axioms FA_pre1275_iff
#print axioms FB_pre1275_iff
#print axioms finite1275_iff_previous
#print axioms finite1275_of_pay
end RectangularH3.DotFiniteNarrow2039
