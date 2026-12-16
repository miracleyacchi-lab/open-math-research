import ShortExactInterval
namespace RectangularH3.ShortPerfect
open ShortPlateau

/-- Every noninitial first representative has surplus strictly smaller
than its invariant slope. No division-based threshold remains. -/
theorem first_margin {a e u t : ℕ} (hg : u+2<a)
    (hs : 0<slope a e u t)
    (j : ℕ) (hj : j=firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat)
    (hj0 : 0<j)
    (hR : expected a (e+2*j) (e+2*j+u)=t+a*j) :
    excess a (e+2*j) u < slope a e u t := by
  have M : ¬ firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat ≤ j-1 := by omega
  rw [firstTick_iff (by omega),not_le] at M
  have G : ((2*(e:ℤ)+J a u)+4*((j:ℤ)-1))*slope a e u t < weight a u := by
    have N := Int.ofNat_lt.mpr M
    push_cast at N
    rw [Int.toNat_of_nonneg hs.le,Int.ofNat_sub hj0] at N
    exact N
  have hF := factorization a (e+2*j) u (expected a (e+2*j) (e+2*j+u)) hg
  rw [hR,offset_shift,width_tick] at hF
  unfold excess
  rw [hR]
  unfold width at hF
  linarith only [G,hF]

#print axioms first_margin
end RectangularH3.ShortPerfect

namespace RectangularH3.ShortPerfect
open ShortPlateau Boundary.Matching SubmissionWave14 SubmissionWave10

def NarrowAbove (n : ℕ) : Prop :=
  ∀ a b u, n<a → 4≤a → a≤b → 0<u → u+2<a →
    (b≤a+1 ∨ excess a b u < slope a b u (expected a b (b+u))) →
    ¬ Covers a b (b+u) → ¬ SlicedZero a b (b+u) →
    GridSpan a b (b+u) (expected a b (b+u))

theorem narrow_iff (n : ℕ) : ShortSeedsAbove n ↔ NarrowAbove n := by
  constructor
  · intro h a b u hn ha hb hu hg _ _ _
    exact G59.short_of_direct_seeds ha hb hu hg (h a u hn ha hu hg)
  · intro h
    apply (reduced_above n).mpr
    intro a u hn ha hu hg e t he _ hs j b hR hc hz
    have hj : j=firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat := rfl
    have hb : b=e+2*j := rfl
    apply G59.complex_of_grid
    apply h a b u hn ha (by omega) hu hg _ hc hz
    by_cases h0 : j=0
    · exact Or.inl (by omega)
    · right
      rw [hR,hb,offset_shift]
      exact first_margin hg hs j hj (by omega) hR

#print axioms narrow_iff
end RectangularH3.ShortPerfect
