import BoxAA1275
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
  box193_mono (B := PFA) (A := beyond Unified109.finiteA) (fun {a b r} q => q.1.1.1) h

theorem FB_of_old (h : Box193 (beyond (Charge101.unmetBox Unified93.fb))) : Box193 PFB :=
  box193_mono (B := PFB) (A := beyond (Charge101.unmetBox Unified93.fb)) (fun {a b r} q => q.1.1.1) h

theorem finite1275_intro (fa : Box193 PFA) (fb : Box193 PFB) : finite1275 := ⟨fa,fb⟩

#print axioms box193_mono
#print axioms box193_of_guardedSpan
#print axioms finite1275_type
#print axioms FA_of_old
#print axioms FB_of_old
#print axioms finite1275_intro
end RectangularH3.DotFiniteNarrow2039
