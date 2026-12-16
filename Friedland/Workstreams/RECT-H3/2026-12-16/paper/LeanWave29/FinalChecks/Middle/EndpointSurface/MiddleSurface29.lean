import U35Bridge
import FourEven
import OddClosedLarge
import NodalPlateau

/-! The two outstanding strips at a fixed pair (a,b).  The upper strip is
indexed by d, not c: one geometrically certified witness per nonempty rank
plateau suffices. The short strip is indexed directly by c. -/

namespace RectangularH3.Middle29
open SplitBatch27.Upper35
variable {a b c : ℕ}

/-- We do not import any of the four-row exceptional certificates here. -/
theorem through_two (ha : 13 ≤ a) (h : Strict a b c)
    (hd : deficit a b c ≤ L a b + 2) : GridSpan a b c (expected a b c) := by
  by_cases h₁ : deficit a b c ≤ L a b + 1
  · exact Nodal.penultimate_grid h h₁
  have h₂ : deficit a b c = L a b + 2 := by omega
  rcases Nat.even_or_odd (a+b) with he | ⟨m,hm⟩
  · exact Four.even_grid h h₂ he
  by_cases hs : c ≤ (expected a b c - c)*(m-1)
  · exact Four.odd_slack_grid h (by omega) h₂ hm hs
  rcases Four.broad_odd_switch_or_residue h (by omega) h₂ hm (lt_of_not_ge hs) with ht | ht
  · exact Four.odd_shared_large_grid h (by omega) h₂ hm ht.1 ht.2
  · have := ht.1
    omega

def Wing (a b : ℕ) : Prop := 13 ≤ a ∧ a ≤ 24 ∧ a ≤ b ∧ b ≤ 64

/-- These are the exact hypotheses of the three proved middle fields,
combined. The third-axis seam lies between 2L-6 and 2L-5. -/
def Interior (a b : ℕ) : Prop :=
  ∀ c, Strict a b c → L a b + 5 ≤ c →
    (c + 6 ≤ 2 * L a b ∨ 3*b < deficit a b c) →
    GridSpan a b c (expected a b c)

def ShortEnds (a b : ℕ) : Prop :=
  ∀ c, Strict a b c → c ≤ L a b + 4 →
    simple a b c = false → ¬ ShortPencil.Wide.Certified a b c →
    GridSpan a b c (expected a b c)

/-- Each d specifies at most one exact c. Empty plateaus require no work. -/
def DeficitEnds (a b : ℕ) : Prop :=
  ∀ d, L a b + 3 ≤ d → d ≤ 3 * b →
    let t := endFor a b d
    Strict a b t → 2 * L a b ≤ t + 5 → expected a b t = a*b - d →
    simple a b t = false → ¬ ShortPencil.Wide.Certified a b t →
    GridSpan a b t (expected a b t)

theorem upper_of_endpoints (ha : 13 ≤ a) (h : Strict a b c)
    (hc : 2 * L a b ≤ c + 5) (hd : deficit a b c ≤ 3*b) (g : DeficitEnds a b) :
    GridSpan a b c (expected a b c) := by
  by_cases small : deficit a b c ≤ L a b + 2
  · exact through_two ha h small
  have hu := h.upper
  have hcap : c ≤ Upper a b - 1 := by omega
  have ht := strict_plateauTop_of_cap h hcap (by omega)
  obtain ⟨hct,_,hr,_⟩ := plateauTop_spec h hcap
  let t := plateauTop a b (expected a b c) (Upper a b - 1)
  apply grid_from_plateauTop h hcap
  apply complex_of_grid
  by_cases hs : simple a b t = true
  · exact simple_grid ht hs
  by_cases hw : ShortPencil.Wide.Certified a b t
  · exact ShortPencil.Wide.certified_grid hw
  have hp := (expected_pos_lt_product h).2
  have he : a*b - deficit a b c = expected a b c := by unfold deficit; omega
  have teq : endFor a b (deficit a b c) = t := by
    unfold endFor
    rw [he]
    rfl
  have key := g (deficit a b c) (by omega) hd
  dsimp only at key
  rw [teq] at key
  exact key ht (hc.trans (Nat.add_le_add_right hct _)) (hr.trans he.symm)
    (Bool.eq_false_iff.mpr hs) hw

theorem two_strips (ha : 13 ≤ a) (mid : Interior a b) :
    (∀ c, Strict a b c → GridSpan a b c (expected a b c)) ↔
      ShortEnds a b ∧ DeficitEnds a b := by
  constructor
  · intro all
    exact ⟨fun c hs _ _ _ => all c hs, fun _ _ _ hs _ _ _ _ => all _ hs⟩
  rintro ⟨s,d⟩ c hs
  by_cases he : c ≤ L a b + 4
  · by_cases hq : simple a b c = true
    · exact simple_grid hs hq
    by_cases hw : ShortPencil.Wide.Certified a b c
    · exact ShortPencil.Wide.certified_grid hw
    exact s c hs he (Bool.eq_false_iff.mpr hq) hw
  by_cases hp : c + 6 ≤ 2 * L a b ∨ 3*b < deficit a b c
  · exact mid c hs (by omega) hp
  exact upper_of_endpoints ha hs (by omega) (by omega) d

#print axioms through_two
#print axioms upper_of_endpoints
#print axioms two_strips
end RectangularH3.Middle29
