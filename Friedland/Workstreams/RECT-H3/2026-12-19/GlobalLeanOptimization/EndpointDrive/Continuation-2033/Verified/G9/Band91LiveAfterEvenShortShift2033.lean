import GeneralEvenShortShiftCut2033
import Band91LiveAfter4692033
namespace RectangularH3.Backwards107
theorem band91_live_after_even_short_shift2033 :
    Strict 13 13 91 ∧ scopeAfterEvenShortShift2033 13 13 91 ∧
      Cap scopeAfterEvenShortShift2033 13 13 91 := by
  obtain ⟨hs,hp,hc⟩ := band91_live_after_first_axis_4692033
  have h₆n : ¬firstAxis7ShortShiftHit2033 13 13 91 := by
    rintro ⟨m,_,ha,_,_⟩
    omega
  have h₆ : scopeAfterFirstAxis7ShortShift2033 13 13 91 := ⟨hp,hc,h₆n⟩
  have hc₆ : Cap scopeAfterFirstAxis7ShortShift2033 13 13 91 :=
    fun hu hnext => hc hu hnext.1
  have hn : ¬evenShortShiftHit2033 13 13 91 := by
    rintro ⟨m,_,_,hb,_,_⟩
    omega
  exact ⟨hs,⟨h₆,hc₆,hn⟩,fun hu hnext => hc₆ hu hnext.1⟩
#print axioms band91_live_after_even_short_shift2033
end RectangularH3.Backwards107
