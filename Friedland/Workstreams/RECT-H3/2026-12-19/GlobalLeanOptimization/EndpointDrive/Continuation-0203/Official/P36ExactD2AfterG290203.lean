import OfficialG29AfterP350203
import P35ExactD2AndG290113

namespace RectangularH3.Backwards107

/-- Cutting the actual G29 endpoint changes the scope and the endpoint
cap, but cannot remove or add either of the two remaining D2 endpoints. -/
theorem p36_second_exact_two_0203 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterG290203 a b c ∧ Cap scopeAfterG290203 a b c ∧
      deficit a b c = L a b+2) ↔ D2P34Candidates0027 a b c := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    exact p35_second_exact_two_0113.mp ⟨hs,hp.1,hp.2.1,he⟩
  · intro h
    have noG29 : ¬ fixedG29Hit0203 a b c := by
      intro hg
      rcases h with h|h
      · have ha := (Prod.mk.inj h).1
        have hn := hg.1
        omega
      · have ha := (Prod.mk.inj h).1
        have hn := hg.1
        omega
    obtain ⟨hs,hp,hc,he⟩ := p35_second_exact_two_0113.mpr h
    exact ⟨hs,⟨hp,hc,noG29⟩,fun hu hn => hc hu hn.1,he⟩

#print axioms p36_second_exact_two_0203
end RectangularH3.Backwards107
