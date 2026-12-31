import ClaudeCentral88
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The part of the central region that actually occurs in the residual
(high deficit `L+b ≤ E`, or the first side 5 with `4b+8 < 5d`).  This is the
minimal input needed from the central-region development. -/
def CentralMin (a b c : ℕ) : Prop :=
  5 ≤ a ∧ a ≤ 8 ∧ 41 ≤ b ∧ L a b + 5 ≤ c ∧ c + 6 ≤ 2 * L a b ∧ deficit a b c ≤ 3 * b ∧
    (L a b + b ≤ deficit a b c ∨ (a = 5 ∧ 4 * b + 8 < 5 * (deficit a b c - L a b)))

def CentralMinV24 : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → CentralMin a b c → GridSpan a b c (expected a b c)

theorem centralMin_le_88 {a b c : ℕ} (h : CentralMin a b c) : Central88 a b c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem centralMin_of_88 (h : Central88V24) : CentralMinV24 := fun st p => h st (centralMin_le_88 p)

/-- The scope projection `after1315 S → S`. -/
theorem to_S {a b c : ℕ} {T : Scope} (h : after1315 T a b c) : T a b c := by
  unfold after1315 after1293 after1267 afterStrongZ after1241 rest1240 before1241 remaining1232
    thin1127 narrow1117 rest1160 at h
  tauto

/-- The tail condition `E < d²` holds on the fixed scope. -/
theorem sq_of_S {a b c : ℕ} (h : S a b c) :
    deficit a b c < (deficit a b c - L a b) * (deficit a b c - L a b) := by
  unfold S U2Sector40.trim1112 tail1098 tail1087 tail1075 at h
  exact h.1.1.1.1.1.2.1

theorem after1329_to_1315 {a b c : ℕ} {T : Scope} (h : after1329 T a b c) : after1315 T a b c ∧ ¬band5 a b c := by
  unfold after1329 after1328 after1327 after1326 after1325 after1324 rest1160 at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩

/-- For the first sides 5, 6, 7 and `b ≥ 501`, every format left in the port on
`after1329 S` lies in the minimal central region. -/
theorem large567 {a b c : ℕ} (st : Strict a b c) (hP : after1329 S a b c)
    (hc : c = smallRankHigh0225 a b (expected a b c)) (hE : deficit a b c ≤ 3 * b)
    (hL : L a b + 5 ≤ c) (ha : 5 ≤ a ∧ a ≤ 7) (hb : 501 ≤ b) : CentralMin a b c := by
  obtain ⟨h1315, nb5⟩ := after1329_to_1315 hP
  have hS : S a b c := to_S h1315
  have sq := sq_of_S hS
  set d := deficit a b c - L a b with hd
  have pos : L a b < deficit a b c := by
    by_contra h0
    have : d = 0 := by omega
    rw [this] at sq; omega
  have eq : deficit a b c = L a b + d := by omega
  obtain ⟨vol, cost⟩ := SmallW.Raw.ApplyZ.volume st eq
  have out := outside1315 h1315 eq sq
  have hl : L a b + 2 = a + b := by unfold L; omega
  refine ⟨ha.1, by omega, by omega, hL, ?_, hE, ?_⟩
  · -- c + 6 ≤ 2L, from c·E ≤ r·L
    rcases (show a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl | rfl | rfl
    · have o := out.1 rfl (by omega)
      have nb : ¬ (15 ≤ d ∧ b < 6 * d ∧ 5 * d ≤ 4 * b + 8) := fun h => nb5 ⟨rfl, h⟩
      have h5 : 4 * b + 8 < 5 * d := by omega
      by_contra hc2
      have : 2 * L 5 b - 5 ≤ c := by omega
      have m := Nat.mul_le_mul_right (deficit 5 b c) this
      nlinarith
    · have o := (out.2.1 rfl (by omega)).2 hb
      by_contra hc2
      have : 2 * L 6 b - 5 ≤ c := by omega
      have m := Nat.mul_le_mul_right (deficit 6 b c) this
      nlinarith
    · have o := (out.2.2 rfl (by omega)).2 hb
      by_contra hc2
      have : 2 * L 7 b - 5 ≤ c := by omega
      have m := Nat.mul_le_mul_right (deficit 7 b c) this
      nlinarith
  · rcases (show a = 5 ∨ a = 6 ∨ a = 7 by omega) with rfl | rfl | rfl
    · have o := out.1 rfl (by omega)
      have nb : ¬ (15 ≤ d ∧ b < 6 * d ∧ 5 * d ≤ 4 * b + 8) := fun h => nb5 ⟨rfl, h⟩
      right; exact ⟨rfl, by omega⟩
    · have o := (out.2.1 rfl (by omega)).2 hb
      left; omega
    · have o := (out.2.2 rfl (by omega)).2 hb
      left; omega

#print axioms large567
end RectangularH3.ClaudeU2

namespace RectangularH3.ClaudeU2
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980

def after1333 (T:Scope) : Scope := rest1160 CentralMin (after1329 T)

theorem r1333_of_min (h : CentralMinV24) :
    secondPort1113 (after1267 S) ↔ secondPort1113 (after1333 S) :=
  r1329.trans (portRest (fun st p _ => h st p))

/-- What remains to be shown after the minimal central input: the port on
`after1333 S`, but only for formats outside `5 ≤ a ≤ 7, 501 ≤ b`
(those are empty by `large567`). -/
def RestObligation : Prop :=
  ∀ {a b c : ℕ}, Strict a b c → ScopeRankTopGuard0711 (after1333 S) a b c →
    deficit a b c ≤ 3 * b → L a b + 5 ≤ c → ¬ (5 ≤ a ∧ a ≤ 7 ∧ 501 ≤ b) →
    ¬band91Hit0013 a b c → ¬fiveGap5SevenHit1338 a b c → ¬halfRemainderHit1520 a b c →
    ¬evenTwoRowSlackHit1520 a b c → ¬oddTwoRowSlackHit1550 a b c → ¬unitRemainderHit1550 a b c →
    ¬partialRemainderHit2101 a b c → ¬freePeriodRemainderHit2135 a b c → ¬twoSlotPeriodHit2135 a b c →
    ¬hybridRowPeriodHit2135 a b c → ¬arbitraryColourPlanHit2135 a b c →
    ¬effectiveFloorRawPeriodHit560185 a b c → CurrentP71.hard a b c (expected a b c) →
    GridSpan a b c (expected a b c)

theorem port_of_rest (h : RestObligation) : secondPort1113 (after1333 S) := by
  intro a b c st g hE hL n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 hard
  by_cases big : 5 ≤ a ∧ a ≤ 7 ∧ 501 ≤ b
  · exfalso
    have hmin := large567 st g.1.1 g.2 hE hL ⟨big.1, big.2.1⟩ big.2.2
    exact g.1.2 hmin
  exact h st g hE hL big n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 hard

/-- Integration: the minimal central input and the remaining obligation give the
fixed U2 target. -/
theorem claudeU2Closed_ofMin (hC : CentralMinV24) (hR : RestObligation) :
    secondPort1113 (after1267 S) :=
  (r1333_of_min hC).mpr (port_of_rest hR)

#print axioms claudeU2Closed_ofMin
end RectangularH3.ClaudeU2
