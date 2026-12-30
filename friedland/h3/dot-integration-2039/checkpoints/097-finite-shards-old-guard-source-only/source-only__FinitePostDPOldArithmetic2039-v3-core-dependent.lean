import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY. The executable arithmetic rates are not substitutes for
    original predicates. Kernel equality and literal projection are mandatory. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

/-- Exact checked selected definition comparison, not a numerical test. -/
theorem rateNumeric_eq2039 (a b : Nat) : rateNumeric2039 a b = Certificate987.rate a b := rfl

/-- Root988.lean: beyond.1.1 is the literal tailBox, and beyond.2 is
    the old rate constraint. Retain both implications; no stronger FA cut. -/
theorem oldArithmeticNumeric_of_beyond2039 {B : Scope} {a b r : Nat}
    (h : beyond B a b r) (range : Certificate987.range a b) :
    oldArithmeticNumeric2039 ⟨a,b,r⟩ = true := by
  have tail : 12≤a → 44≤b → (16≤a ∨ 4*(a*b-r+1)≤a*b) → 3*L a b<a*b-r := h.1.1.2
  have rate : 25≤a ∨ 2*L a b≤a*b-r → a*b*Certificate987.rate a b<1000*(a*b-r) := h.2 range
  change decide (OldArithmeticNumeric2039 a b r)=true
  refine decide_eq_true ⟨?_,?_⟩
  · intro ha hb side
    rw [LNumeric_eq2039]
    exact tail ha hb side
  · intro side
    rw [LNumeric_eq2039] at side
    rw [rateNumeric_eq2039]
    exact rate side

/-- Every actual post-DP FA row meets the rate range, not necessarily the
    extra 2L≤E rate antecedent. The opposite 25≤a is impossible here. -/
theorem oldArithmeticNumeric_of_postFA2039 {a b r : Nat}
    (p : PostDPFA2039 a b r) (w : literalFiniteWindow0031 a b r) :
    oldArithmeticNumeric2039 ⟨a,b,r⟩ = true := by
  have base : beyond Unified109.finiteA a b r := p.1.1.1.1
  obtain ⟨ha,na,hb,_⟩ := fa_width2039 p.1
  have ab : a≤b := w.2.1
  have range : Certificate987.range a b := ⟨ha,by omega,ab,fun _=>hb,fun h=>by omega⟩
  exact oldArithmeticNumeric_of_beyond2039 base range

/-- FB meets the exact rate range and rate antecedent unconditionally.
    Its tail antecedent still includes 44≤b. -/
theorem oldArithmeticNumeric_of_postFB2039 {a b r : Nat}
    (p : PostDPFB2039 a b r) (w : literalFiniteWindow0031 a b r) :
    oldArithmeticNumeric2039 ⟨a,b,r⟩ = true := by
  have base : beyond (Charge101.unmetBox Unified93.fb) a b r := p.1.1.1.1
  obtain ⟨ha,na,ratio,_,_⟩ := fb_width_postDP2039 p
  have ab : a≤b := w.2.1
  have range : Certificate987.range a b := ⟨by omega,na,ab,fun h=>by omega,fun _=>ratio⟩
  exact oldArithmeticNumeric_of_beyond2039 base range

/-- Useful tight FB rank bound, independent of any table. -/
theorem postFB_rate_rank_cap2039 {a b r : Nat}
    (p : PostDPFB2039 a b r) (w : literalFiniteWindow0031 a b r) :
    r≤a*b-(a*b*rateNumeric2039 a b/1000+1) := by
  have h : OldArithmeticNumeric2039 a b r :=
    of_decide_eq_true (oldArithmeticNumeric_of_postFB2039 p w)
  have ha := (fb_width_postDP2039 p).1
  have rate := h.2 (.inl ha)
  have hdiv : a*b*rateNumeric2039 a b/1000<a*b-r :=
    (Nat.div_lt_iff_lt_mul (by decide : 0<1000)).mpr (by simpa only [Nat.mul_comm 1000] using rate)
  omega

/-- No unconditional tail bound is asserted when b<44. -/
theorem postFB_tail_rank_cap2039 {a b r : Nat}
    (p : PostDPFB2039 a b r) (w : literalFiniteWindow0031 a b r) (hb : 44≤b) :
    r≤a*b-(3*LNumeric2039 a b+1) := by
  have h : OldArithmeticNumeric2039 a b r :=
    of_decide_eq_true (oldArithmeticNumeric_of_postFB2039 p w)
  have ha := (fb_width_postDP2039 p).1
  have z := h.1 (by omega) hb (.inl (by omega))
  omega

#print axioms rateNumeric_eq2039
#print axioms oldArithmeticNumeric_of_beyond2039
#print axioms oldArithmeticNumeric_of_postFA2039
#print axioms oldArithmeticNumeric_of_postFB2039
#print axioms postFB_rate_rank_cap2039
#print axioms postFB_tail_rank_cap2039
end RectangularH3.DotFiniteNarrow2039
