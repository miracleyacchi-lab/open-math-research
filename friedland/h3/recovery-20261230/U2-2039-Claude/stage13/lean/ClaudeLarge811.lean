import ClaudeLarge567
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 8000000

theorem ceil_mul_lt (x y : ℕ) (hy : 0 < y) : (x ⌈/⌉ y) * y < x + y := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have := Nat.div_mul_le_self (x + y - 1) y
  omega

/-- V24 Theorem 7.12 (一) region, in the closed form `ThirdV.Corr715`
(the integer test of `ready1241`), for `8 ≤ a ≤ 11`, `b ≥ 501` and
`(a-4)d < L`, `E < d²`. -/
theorem corr_small {a b d L E r : ℕ} (ha : 8 ≤ a) (ha' : a ≤ 11) (hb : 501 ≤ b)
    (hl : L + 2 = a + b) (hE : E = L + d) (hr : r + E = a * b)
    (hsmall : (a - 4) * d < L) (hsq : E < d * d) :
    ThirdV.Corr715 a b E r d L := by
  have d4 : 4 * d < L := by
    have : 4 * d ≤ (a - 4) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have d23 : 23 ≤ d := by
    by_contra h
    have : d * d ≤ 22 * 22 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have Lpos : 0 < L := by omega
  have dpos : 0 < d := by omega
  -- r ≥ 5E
  have r5 : 5 * E ≤ r := by
    have hab : 6 * E ≤ a * b := by
      have : 8 * b ≤ a * b := Nat.mul_le_mul_right b ha
      omega
    omega
  have rE : 0 < r - E := by omega
  -- bounds on the two ceilings
  set k1 := E * E ⌈/⌉ (d * L) with hk1
  set k2 := E * r ⌈/⌉ (d * (r - E)) with hk2
  have b1 := ceil_mul_lt (E * E) (d * L) (Nat.mul_pos dpos Lpos)
  have b2 := ceil_mul_lt (E * r) (d * (r - E)) (Nat.mul_pos dpos rE)
  rw [← hk1] at b1
  rw [← hk2] at b2
  have kd1 : 4 * (k1 * d) < 5 * L + 16 * d := by
    by_contra h
    have h' : 5 * L + 16 * d ≤ 4 * (k1 * d) := by omega
    have := Nat.mul_le_mul_right L h'
    have e2 : E * E = L * L + 2 * d * L + d * d := by rw [hE]; ring
    have : d * d ≤ d * L := Nat.mul_le_mul_left d (by omega)
    nlinarith
  have kd2 : 4 * (k2 * d) < 5 * L + 16 * d := by
    by_contra h
    have h' : 5 * L + 16 * d ≤ 4 * (k2 * d) := by omega
    have m := Nat.mul_le_mul_right (r - E) h'
    have er : E * r = E * (r - E) + E * E := by
      have : r = (r - E) + E := by omega
      conv_lhs => rw [this]
      ring
    have ee : 4 * (E * E) ≤ E * (r - E) := by
      have : 4 * E ≤ r - E := by omega
      calc 4 * (E * E) = E * (4 * E) := by ring
        _ ≤ E * (r - E) := Nat.mul_le_mul_left E this
    nlinarith
  set k := ThirdV.K715 E r d L with hk
  have kd : 4 * (k * d) < 5 * L + 16 * d := by
    have : k = max k1 k2 := rfl
    rcases le_total k1 k2 with h | h
    · rw [this, max_eq_right h]; exact kd2
    · rw [this, max_eq_left h]; exact kd1
  have kL : 92 * k < 5 * L + 368 := by
    by_contra h
    have h' : 5 * L + 368 ≤ 92 * k := by omega
    have : 23 * (4 * k - 16) ≤ d * (4 * k - 16) := Nat.mul_le_mul_right _ d23
    have e : d * (4 * k - 16) = 4 * (k * d) - 16 * d := by
      rw [Nat.mul_sub]; ring_nf
    omega
  set t := k ⌈/⌉ (a - 2) with ht
  have bt := ceil_mul_lt k (a - 2) (by omega)
  rw [← ht] at bt
  have td : 4 * (a - 2) * (t * d) < 5 * L + 16 * d + 4 * (a - 2) * d := by
    have m := Nat.mul_lt_mul_of_pos_right bt dpos
    nlinarith
  have ad : 4 * (a - 2) * d < 4 * L + 8 * d := by
    have : (a - 2) * d = (a - 4) * d + 2 * d := by
      have : a - 2 = (a - 4) + 2 := by omega
      rw [this]; ring
    have e4 : 4 * (a - 2) * d = 4 * ((a - 2) * d) := by ring
    omega
  have td' : 24 * (t * d) < 15 * L := by
    have h24 : 24 * (t * d) ≤ 4 * (a - 2) * (t * d) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · -- t * D ≤ b - k
    have e : t * (d + (a - 2)) = t * d + t * (a - 2) := by ring
    show t * (d + (a - 2)) ≤ b - k
    rw [e]
    omega
  · show d + (a - 2) + t * d ≤ b - k
    omega

/-- The scope facts needed below. -/
theorem facts1315 {a b c : ℕ} {T : Scope} (h : after1315 T a b c) :
    ¬ usableStrongZ a b c ∧ ¬ ready1241 a b c := by
  unfold after1315 after1293 after1267 afterStrongZ after1241 rest1160 at h
  tauto

/-- For `8 ≤ a ≤ 11` and `b ≥ 501`, every format left in the port on
`after1329 S` lies in the minimal central region (and then `a = 8`). -/
theorem large811 {a b c : ℕ} (st : Strict a b c) (hP : after1329 S a b c)
    (hc : c = smallRankHigh0225 a b (expected a b c)) (hE : deficit a b c ≤ 3 * b)
    (hL : L a b + 5 ≤ c) (ha : 8 ≤ a ∧ a ≤ 11) (hb : 501 ≤ b) : CentralMin a b c := by
  obtain ⟨h1315, -⟩ := after1329_to_1315 hP
  have hS : S a b c := to_S h1315
  have sq := sq_of_S hS
  obtain ⟨nZ, nR⟩ := facts1315 h1315
  set d := deficit a b c - L a b with hd
  have pos : L a b < deficit a b c := by
    by_contra h0
    have : d = 0 := by omega
    rw [this] at sq; omega
  have eq : deficit a b c = L a b + d := by omega
  obtain ⟨vol, cost⟩ := SmallW.Raw.ApplyZ.volume st eq
  have hl : L a b + 2 = a + b := by unfold L; omega
  by_cases big : L a b ≤ (a - 4) * d
  · -- middleZ fails, so a = 8 and 14b < 5E
    have thr : MediumY.thresholdY a ≤ b := by
      unfold MediumY.thresholdY; split_ifs <;> omega
    have h8 : a = 8 ∧ 14 * b < 5 * deficit a b c := by
      by_contra hn
      apply nZ
      left
      right; right; right; right
      refine ⟨ha.1, ha.2, hE, Or.inl ⟨thr, ?_, ?_⟩⟩
      · rw [← hd]; exact big
      · intro h8'; by_contra h5; exact hn ⟨h8', by omega⟩
    obtain ⟨rfl, h5⟩ := h8
    refine ⟨by omega, by omega, by omega, hL, ?_, hE, Or.inl (by unfold L at *; omega)⟩
    by_contra hc2
    have : 2 * L 8 b - 5 ≤ c := by omega
    have m := Nat.mul_le_mul_right (deficit 8 b c) this
    nlinarith
  · exfalso
    apply nR
    refine ⟨by omega, ?_⟩
    rw [← hd]
    exact corr_small ha.1 ha.2 hb hl eq (by omega) (by omega) sq

#print axioms corr_small
#print axioms large811
end RectangularH3.ClaudeU2

namespace RectangularH3.ClaudeU2
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980

/-- The remaining obligation after the minimal central input and the large-`b`
lemmas `large567`, `large811`: the port on `after1333 S` outside `5 ≤ a ≤ 11, 501 ≤ b`. -/
def RestObligation2 : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → ScopeRankTopGuard0711 (after1333 S) a b c →
    deficit a b c ≤ 3 * b → L a b + 5 ≤ c → ¬ (5 ≤ a ∧ a ≤ 11 ∧ 501 ≤ b) →
    ¬band91Hit0013 a b c → ¬fiveGap5SevenHit1338 a b c → ¬halfRemainderHit1520 a b c →
    ¬evenTwoRowSlackHit1520 a b c → ¬oddTwoRowSlackHit1550 a b c → ¬unitRemainderHit1550 a b c →
    ¬partialRemainderHit2101 a b c → ¬freePeriodRemainderHit2135 a b c → ¬twoSlotPeriodHit2135 a b c →
    ¬hybridRowPeriodHit2135 a b c → ¬arbitraryColourPlanHit2135 a b c →
    ¬effectiveFloorRawPeriodHit560185 a b c → CurrentP71.hard a b c (expected a b c) →
    GridSpan a b c (expected a b c)

theorem port_of_rest2 (h : RestObligation2) : secondPort1113 (after1333 S) := by
  intro a b c st g hE hL n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 hard
  by_cases big : 5 ≤ a ∧ a ≤ 11 ∧ 501 ≤ b
  · exfalso
    by_cases a7 : a ≤ 7
    · exact g.1.2 (large567 st g.1.1 g.2 hE hL ⟨big.1, a7⟩ big.2.2)
    · exact g.1.2 (large811 st g.1.1 g.2 hE hL ⟨by omega, big.2.1⟩ big.2.2)
  exact h st g hE hL big n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 hard

theorem claudeU2Closed_ofMin2 (hC : CentralMinV24) (hR : RestObligation2) :
    secondPort1113 (after1267 S) :=
  (r1333_of_min hC).mpr (port_of_rest2 hR)

#print axioms claudeU2Closed_ofMin2
end RectangularH3.ClaudeU2
