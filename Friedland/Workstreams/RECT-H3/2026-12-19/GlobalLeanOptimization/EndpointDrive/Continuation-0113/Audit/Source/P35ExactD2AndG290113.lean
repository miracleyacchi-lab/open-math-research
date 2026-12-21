import P34LiveAndExactD20027
import OfficialBandAfterP340027

namespace RectangularH3.Backwards107

theorem p35_second_exact_two_0113 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterBand0027 a b c ∧ Cap scopeAfterBand0027 a b c ∧
      deficit a b c=L a b+2) ↔ D2P34Candidates0027 a b c := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    exact p34_second_exact_two_0027.mp ⟨hs,hp.1,hp.2.1,he⟩
  · intro h
    have h₀ : ¬ fixedBandHit0027 a b c := by
      intro hh
      rcases h with h|h
      · have ha := (Prod.mk.inj h).1
        have hn := hh.1
        omega
      · have ha := (Prod.mk.inj h).1
        have hn := hh.1
        omega
    obtain ⟨hs,hp,hc,he⟩ := p34_second_exact_two_0027.mpr h
    exact ⟨hs,⟨hp,hc,h₀⟩,fun hu hn => hc hu hn.1,he⟩

theorem p35_second_ranks_0113 :
    expected 4 25 66 = 71 ∧ expected 4 27 72 = 77 := by
  constructor <;> decide +kernel

theorem g29_live_p35_0113 :
    Strict 25 47 75 ∧ scopeAfterBand0027 25 47 75 ∧ Cap scopeAfterBand0027 25 47 75 := by
  obtain ⟨hs,hp,hc⟩ := g29_live_p34_0027
  refine ⟨hs,⟨hp,hc,?_⟩,fun hu hn => hc hu hn.1⟩
  unfold fixedBandHit0027
  decide +kernel

#print axioms p35_second_exact_two_0113
#print axioms p35_second_ranks_0113
#print axioms g29_live_p35_0113
end RectangularH3.Backwards107
