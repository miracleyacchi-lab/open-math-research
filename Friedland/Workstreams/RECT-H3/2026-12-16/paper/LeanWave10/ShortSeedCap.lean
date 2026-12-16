import Wave10Short

namespace RectangularH3.SubmissionWave10
open scoped Nat
open ShortPlateau

def seedWidthCap (a : ℕ) : ℕ := a+1+2*((a*(a-2)^2) ⌈/⌉ 4)

theorem product_bound {a u : ℕ} (hu : u+2<a) : D a u * J a u≤(a-2)^2 := by
  have ha : a=D a u+u+2 := by unfold D; omega
  have hj : J a u=D a u+2*u := by unfold D J; omega
  have hs : a-2=D a u+u := by omega
  rw [hj,hs]
  nlinarith [Nat.zero_le (u*u)]

theorem width_bound {a u e t : ℕ} (he : e≤a+1) (hu : u+2<a)
    (hs : 0<slope a e u t) :
    let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
    e+2*j≤seedWidthCap a := by
  let s := (slope a e u t).toNat
  have hsp : 0<s := by dsimp [s]; omega
  let Q := (a*(a-2)^2) ⌈/⌉ 4
  have hQ : a*(a-2)^2≤4*Q := (ceilDiv_le_iff_le_mul (by decide : 0<4)).1 le_rfl
  have hprod : a*D a u*J a u≤a*(a-2)^2 := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (product_bound hu)
  have H : firstTick (a*D a u*J a u) (2*e+J a u) s≤Q := by
    apply (firstTick_iff hsp).2
    have hm := Nat.mul_le_mul (show 4*Q≤(2*e+J a u+4*Q) by omega) (show 1≤s by omega)
    rw [Nat.mul_one] at hm
    exact hprod.trans (hQ.trans hm)
  change e+2*firstTick (a*D a u*J a u) (2*e+J a u) s≤a+1+2*Q
  omega

/-- For each fixed first axis, the short-axis geometry reduces to an
explicit finite width bound, with no width cutoff guessed by a search. -/
theorem short_of_bounded_seed_width {a b c : ℕ} (h : Strict a b c) (hc : c≤L a b)
    (seeds : ∀ e v, Strict a e v → v<L a e → e≤seedWidthCap a →
      GridSpan a e v (expected a e v)) :
    GridSpan a b c (expected a b c) := by
  by_cases he : c=L a b
  · exact ShortJoint.diagonal_all (by have := h.first; omega) (by
      have := h.first; have := h.ordered₁; omega) he
  let u := c-b
  have hu : 0<u := by have := h.ordered₂; dsimp [u]; omega
  have hg : u+2<a := by have := h.ordered₂; unfold L at hc he; dsimp [u]; omega
  have hc' : c=b+u := by have := h.ordered₂; dsimp [u]; omega
  rw [hc']
  apply G59.short_of_direct_seeds h.first h.ordered₁ hu hg
  intro e t he _ hs
  dsimp only
  intro _
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  change SpanAt a (e+2*j) (e+2*j+u)
  have hw : a≤e+2*j := by omega
  have hS := short_strict_of_gap h.first hw hu hg
  have hL : e+2*j+u<L a (e+2*j) := by unfold L; omega
  exact G59.complex_of_grid (seeds (e+2*j) (e+2*j+u) hS hL (width_bound (by omega) hg hs))

#print axioms short_of_bounded_seed_width
end RectangularH3.SubmissionWave10
