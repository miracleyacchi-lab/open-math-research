import OfficialD2SecondPressure0005
import P33LiveBandAndG290027
import OfficialD2FirstPressure0005
import D2ExactP320005

namespace RectangularH3.Backwards107

def D2P33Candidates0027 (a b c : ℕ) : Prop :=
    (a,b,c)=(4,25,66) ∨ (a,b,c)=(4,27,72) ∨ (a,b,c)=(6,11,43)

theorem p33_second_exact_three_0027 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterD2FirstPressure0005 a b c ∧
      Cap scopeAfterD2FirstPressure0005 a b c ∧ deficit a b c=L a b+2) ↔
    D2P33Candidates0027 a b c := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    rcases p32_second_exact_four_0005.mp ⟨hs,hp.1,hp.2.1,he⟩ with h|h|h|h
    · exact (hp.2.2 h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro h
    have h₀ : ¬ d2FirstPressureHit0005 a b c := by
      intro hh
      unfold D2P33Candidates0027 at h
      unfold d2FirstPressureHit0005 at hh
      have he (x y z : ℕ) (s : (a,b,c)=(x,y,z)) : (x,y,z)=(4,11,25) :=
        s.symm.trans hh
      rcases h with h|h|h
      · exact (by decide : (4,25,66) ≠ ((4,11,25) : ℕ×ℕ×ℕ)) (he _ _ _ h)
      · exact (by decide : (4,27,72) ≠ ((4,11,25) : ℕ×ℕ×ℕ)) (he _ _ _ h)
      · exact (by decide : (6,11,43) ≠ ((4,11,25) : ℕ×ℕ×ℕ)) (he _ _ _ h)
    have hp32 : D2P32Candidates0005 a b c := Or.inr h
    obtain ⟨hs,hp,hc,he⟩ := p32_second_exact_four_0005.mpr hp32
    exact ⟨hs,⟨hp,hc,h₀⟩,fun hu hn => hc hu hn.1,he⟩

def D2P34Candidates0027 (a b c : ℕ) : Prop :=
    (a,b,c)=(4,25,66) ∨ (a,b,c)=(4,27,72)

theorem p34_second_exact_two_0027 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterD2SixEleven0005 a b c ∧
      Cap scopeAfterD2SixEleven0005 a b c ∧ deficit a b c=L a b+2) ↔
    D2P34Candidates0027 a b c := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    rcases p33_second_exact_three_0027.mp ⟨hs,hp.1,hp.2.1,he⟩ with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hp.2.2 h).elim
  · intro h
    have h₀ : ¬ d2SixElevenHit0005 a b c := by
      intro hh
      unfold D2P34Candidates0027 at h
      unfold d2SixElevenHit0005 at hh
      rcases h with h|h
      · exact (by decide : (4,25,66) ≠ ((6,11,43) : ℕ×ℕ×ℕ)) (h.symm.trans hh)
      · exact (by decide : (4,27,72) ≠ ((6,11,43) : ℕ×ℕ×ℕ)) (h.symm.trans hh)
    have h33 : D2P33Candidates0027 a b c := by
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨hs,hp,hc,he⟩ := p33_second_exact_three_0027.mpr h33
    exact ⟨hs,⟨hp,hc,h₀⟩,fun hu hn => hc hu hn.1,he⟩

theorem band_live_p34_0027 :
    Strict 13 13 95 ∧ scopeAfterD2SixEleven0005 13 13 95 ∧ Cap scopeAfterD2SixEleven0005 13 13 95 := by
  obtain ⟨hs,hp,hc⟩ := band_live_p33_0027
  refine ⟨hs,⟨hp,hc,?_⟩,fun hu hn => hc hu hn.1⟩
  unfold d2SixElevenHit0005
  decide +kernel

theorem g29_live_p34_0027 :
    Strict 25 47 75 ∧ scopeAfterD2SixEleven0005 25 47 75 ∧ Cap scopeAfterD2SixEleven0005 25 47 75 := by
  obtain ⟨hs,hp,hc⟩ := g29_live_p33_0027
  refine ⟨hs,⟨hp,hc,?_⟩,fun hu hn => hc hu hn.1⟩
  unfold d2SixElevenHit0005
  decide +kernel

#print axioms p34_second_exact_two_0027
#print axioms band_live_p34_0027
#print axioms g29_live_p34_0027

#print axioms p33_second_exact_three_0027
end RectangularH3.Backwards107
