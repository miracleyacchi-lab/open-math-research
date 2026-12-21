import OfficialSmallSecond2320

namespace RectangularH3.Backwards107

/-- The differences used by the P28 arithmetic are nonnegative on the
actual strict domain, independently of truncation assumptions on d. -/
theorem strict_slack_nonnegative_2320 {a b c : ℕ} (hs : Strict a b c) :
    c ≤ expected a b c ∧ deficit a b c * c ≤ expected a b c * L a b := by
  have ha := hs.first
  have hR := expected_pos_lt_product hs
  have hAB : 2≤a+b := by omega
  have hden : 0<L a b+c := by unfold L; omega
  exact ⟨(Packet.Multi.Spare.ceiling_bounds hs).1.le,
    ((critical_plateau hAB hR.1 hR.2.le hden).mp (rfl : expected a b c = expected a b c)).2⟩

theorem strict_slack_readback_2320 {a b c : ℕ} (hs : Strict a b c) :
    ((expected a b c-c : ℕ):ℤ) = (expected a b c:ℤ) - c ∧
    ((expected a b c*L a b-deficit a b c*c : ℕ):ℤ) =
      (expected a b c:ℤ)*L a b-(deficit a b c:ℤ)*c := by
  obtain ⟨hR,hE⟩ := strict_slack_nonnegative_2320 hs
  exact ⟨Nat.cast_sub hR,by simp only [Nat.cast_sub hE,Nat.cast_mul]⟩

theorem p28_retains_cap_full_2320 {a b c : ℕ}
    (h : scopeAfterAdaptiveRemainder2258 a b c) : Cap full a b c := by
  repeat' first | exact h.2.1 | replace h := h.1

/-- At a genuine interior plateau endpoint, the slack is smaller than
the deficit.  The top boundary c+1=Upper is not asserted here. -/
theorem p28_interior_end_slack_lt_2320 {a b c : ℕ}
    (hs : Strict a b c) (hp : scopeAfterAdaptiveRemainder2258 a b c)
    (hu : c+1<Upper a b) :
    expected a b c*L a b-deficit a b c*c < deficit a b c := by
  let r := expected a b c
  let E := deficit a b c
  have ha := hs.first
  have hR := expected_pos_lt_product hs
  have hAB : 2≤a+b := by omega
  have hden : 0<L a b+c := by unfold L; omega
  have hden' : 0<L a b+(c+1) := by omega
  have hh := (critical_plateau hAB hR.1 hR.2.le hden).mp (rfl : expected a b c = r)
  have hupper : E*c≤r*L a b := hh.2
  by_contra! h
  apply (p28_retains_cap_full_2320 hp) hu trivial
  change expected a b (c+1)=r
  apply (critical_plateau hAB hR.1 hR.2.le hden').mpr
  constructor
  · exact hh.1.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ c))
  · change E*(c+1)≤r*L a b
    rw [Nat.mul_add,Nat.mul_one]
    change E≤r*L a b-E*c at h
    omega

/-- P28's genuine d≥3 small-width complement, not an extra cut. -/
theorem p28_small_deficit_slack_fails_2320 {a b c : ℕ}
    (hp : scopeAfterAdaptiveRemainder2258 a b c)
    (hd : 3 ≤ deficit a b c-L a b)
    (hL : 2*(deficit a b c-L a b)≤L a b) :
    expected a b c*L a b-deficit a b c*c <
      (expected a b c-c)*(L a b%(deficit a b c-L a b)) := by
  by_contra! hx
  exact hp.2.2 ⟨hd,hL,hx⟩

/-- For a≥9 the remaining second-deficit endpoints are necessarily the
odd near-square orientation and must actually fail the slack test. -/
theorem p29_second_nearsquare_2320 {a b c : ℕ}
    (hs : Strict a b c) (hp : scopeAfterSmallSecond2320 a b c) (ha : 9 ≤ a)
    (hE : deficit a b c = L a b+2) :
    b=a+1 ∧ L a b%2=1 ∧
      expected a b c*L a b-deficit a b c*c < expected a b c-c := by
  have hab := hs.ordered₁
  have hw : 8≤L a b := by unfold L; omega
  have hslack : ¬(expected a b c-c)*(L a b%2) ≤
      expected a b c*L a b-deficit a b c*c := fun h => hp.2.2 ⟨hw,hE,h⟩
  have hm : L a b%2=1 := by
    by_contra hn
    have h0 : L a b%2=0 := by omega
    exact hslack (by simp [h0])
  have hodd : (a+b)%2=1 := by unfold L at hm; omega
  have hb3 : ¬a+3≤b := by
    intro h
    apply hp.1.1.2.2
    exact Or.inl ⟨by omega,hE,hodd,by omega,by omega⟩
  have hh := Nat.lt_of_not_ge hslack
  rw [hm,Nat.mul_one] at hh
  exact ⟨by omega,hm,hh⟩

#print axioms p29_second_nearsquare_2320
#print axioms strict_slack_readback_2320
#print axioms p28_interior_end_slack_lt_2320
#print axioms p28_small_deficit_slack_fails_2320
end RectangularH3.Backwards107
