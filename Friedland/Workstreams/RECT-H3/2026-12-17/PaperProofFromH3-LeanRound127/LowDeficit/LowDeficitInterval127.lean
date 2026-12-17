import OfficialCore107

/-! Width-free low defect, not the fixed third gap.
This module only translates critical-rank intervals, including the active
early-first cutoff. Geometric conclusions are in the separate lift module. -/
namespace RectangularH3.LowDeficit127
open scoped Nat

/-- E fixes R; the open lower ceiling constraint gives a strict
inequality, translated to a floor followed by +1. -/
def liveLo (a b e : Nat) : Nat :=
  max (L a b + 5) (((a*b - e - 1) * L a b) / (e+1) + 1)

def liveHi (a b e : Nat) : Nat :=
  min (Upper a b - 1) (((a*b - e) * L a b) / e)

theorem live_iff {a b c e : Nat} (ha : 13 ≤ a) (hab : a ≤ b)
    (he : 0 < e) (hR : 0 < a*b-e) :
    (Strict a b c ∧ L a b + 5 ≤ c ∧ deficit a b c = e) ↔
      liveLo a b e ≤ c ∧ c ≤ liveHi a b e := by
  have hab2 : 2 ≤ a+b := by omega
  have hL : 0 < L a b := by unfold L; omega
  have hden : 0 < L a b+c := by omega
  have hmax : a*b-e ≤ a*b := Nat.sub_le _ _
  have hsub : a*b-(a*b-e)=e := by omega
  have hbasic := critical_plateau (a := a) (b := b) (c := c) hab2 hR hmax hden
  rw [hsub] at hbasic
  have hlow :
      ((a*b-e-1)*L a b)/(e+1)+1 ≤ c ↔ (a*b-e-1)*L a b < (e+1)*c := by
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < e+1), Nat.mul_comm c]
  have hhigh : c ≤ ((a*b-e)*L a b)/e ↔ e*c ≤ (a*b-e)*L a b := by
    rw [Nat.le_div_iff_mul_le he, Nat.mul_comm c]
  have hUpper : 0 < Upper a b := by unfold Upper; exact Nat.mul_pos (by omega) (by omega)
  constructor
  · rintro ⟨hs,hl,hE⟩
    have hcrit : expected a b c = a*b-e := by unfold deficit at hE; omega
    obtain ⟨h₁,h₂⟩ := hbasic.mp hcrit
    exact ⟨max_le hl (hlow.mpr h₁),le_min (by have := hs.upper; omega) (hhigh.mpr h₂)⟩
  · rintro ⟨hl,hh⟩
    have hg : L a b+5 ≤ c := (le_max_left _ _).trans hl
    have hlt : b < c := by unfold L at hg; omega
    have hu : c < Upper a b := by
      have hcap := hh.trans (min_le_left _ _)
      omega
    have hcrit := hbasic.mpr
        ⟨hlow.mp ((le_max_right _ _).trans hl), hhigh.mp (hh.trans (min_le_right _ _))⟩
    exact ⟨⟨by omega,hab,hlt,hu⟩,hg,by unfold deficit; rw [hcrit,hsub]⟩

theorem critical_at_liveHi {a b c e : Nat} (ha : 13 ≤ a) (hab : a ≤ b)
    (he : 0 < e) (hR : 0 < a*b-e)
    (h : Strict a b c) (hg : L a b + 5 ≤ c) (hE : deficit a b c = e) :
    let d := liveHi a b e
    c ≤ d ∧ Strict a b d ∧ L a b + 5 ≤ d ∧ deficit a b d = e ∧
      expected a b c = expected a b d := by
  obtain ⟨hl,hh⟩ := (live_iff ha hab he hR).mp ⟨h,hg,hE⟩
  obtain ⟨h',hg',hE'⟩ := (live_iff ha hab he hR).mpr ⟨hl.trans hh,le_rfl⟩
  have hr : expected a b c = a*b-e := by unfold deficit at hE; omega
  have hr' : expected a b (liveHi a b e) = a*b-e := by unfold deficit at hE'; omega
  exact ⟨hh,h',hg',hE',hr.trans hr'.symm⟩

#print axioms live_iff
#print axioms critical_at_liveHi
end RectangularH3.LowDeficit127
