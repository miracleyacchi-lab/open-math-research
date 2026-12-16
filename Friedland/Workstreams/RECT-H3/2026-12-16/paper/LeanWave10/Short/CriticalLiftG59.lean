import HardCriticalG59
import ManyPair
import GlobalEasyG59
import ShortDirectSeeds
import OddFinal
namespace RectangularH3.G59
noncomputable section
open scoped Nat

theorem complex_of_grid {a b c r : ℕ} (h : GridSpan a b c r) :
    ComplexSpan a b c r := by
  obtain ⟨x,y,z,h⟩ := h
  exact ⟨fun t i => (x t i).val,fun t j => (y t j).val,fun t l => (z t l).val,h⟩

theorem short_width_two {a b c : ℕ} (ha : 4≤a) (hab : a≤b) (hbc : b<c)
    (hc : c+2<a+b) (h : SpanAt a b c) :
    ComplexSpan a (b+2) (c+2) (expected a b c+a) := by
  let r := expected a b c
  let k := 2*r/a
  let ell := a-(2*r)%a
  rcases dichotomy ha hab hbc.le hc with he | hh
  · exact easy_width_two (by omega) hbc.le (by omega) he h
  · obtain ⟨hk,hkb,hbk,he,hel,hquota⟩ := hard_critical_gates ha hab hbc hc hh
    change 4≤k at hk
    change k+1≤b at hkb
    change b≤2*k at hbk
    change 1≤ell at he
    change 2*ell≤a at hel
    change 2*r=a*k+(a-ell) at hquota
    change b+c=2*k+(a-1) at hh
    by_cases h1 : ell=1
    · rw [h1] at hquota
      exact hard_width_single ha (by omega) hquota hbc.le hkb hbk hh h
    · exact complex_of_grid (ShortEdges.Many.hard_width_many_grid ha hk (by omega)
        hel hquota hbc.le hkb hbk hh h)

theorem short_of_direct_seeds {a b u : ℕ} (ha : 4≤a) (hb : a≤b) (hu : 0<u)
    (hgap : u+2<a)
    (seeds : ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < ShortPlateau.slope a e u t →
      let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
        (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
      expected a (e+2*j) (e+2*j+u)=t+a*j → SpanAt a (e+2*j) (e+2*j+u)) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  apply ShortPlateau.all_widths_direct hgap hb seeds
  intro w hw hs h
  unfold SpanAt
  rw [hs,show w+2+u=w+u+2 by omega]
  exact short_width_two ha hw (by omega) (by omega) h

theorem short_upper_of_seeds (seeds : ∀ a u, 4≤a → 0<u → u+2<a →
    ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < ShortPlateau.slope a e u t →
      let j := ShortPlateau.firstTick (a*ShortPlateau.D a u*ShortPlateau.J a u)
        (2*e+ShortPlateau.J a u) (ShortPlateau.slope a e u t).toNat
      expected a (e+2*j) (e+2*j+u)=t+a*j → SpanAt a (e+2*j) (e+2*j+u))
    {a b c : ℕ} (h : Strict a b c) (hc : c≤L a b) : GridSpan a b c (expected a b c) := by
  by_cases he : c=L a b
  · exact ShortJoint.diagonal_all (by have := h.first; omega) (by
      have := h.first; have := h.ordered₁; omega) he
  let u := c-b
  have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hg : u+2<a := by
    have := h.first
    have := h.ordered₁
    have := h.ordered₂
    unfold L at hc he
    dsimp [u]
    omega
  have hC : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  rw [hC]
  exact short_of_direct_seeds h.first h.ordered₁ hu hg (seeds a u h.first hu hg)
#print axioms short_width_two
#print axioms short_of_direct_seeds
#print axioms short_upper_of_seeds
end
end RectangularH3.G59
