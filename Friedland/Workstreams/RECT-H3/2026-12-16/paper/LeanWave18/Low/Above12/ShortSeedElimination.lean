import ShortOuterStrips
import ShortSeedDispatch
import Wave14FamilyRoutes

namespace RectangularH3.ShortPerfect
open ShortPlateau Boundary.Matching SubmissionWave14 SubmissionWave10

/-- Matching on a possibly much smaller width, followed by geometric lifting. -/
def MatchRay (a b u : ℕ) : Prop :=
  ∃ w k : ℕ, a≤w ∧ b=w+2*k ∧
    (Covers a w (w+u) ∨ SlicedZero a w (w+u)) ∧
    expected a b (b+u)=expected a w (w+u)+a*k

theorem match_ray {a b u : ℕ} (ha : 4≤a) (hu : 0<u) (hg : u+2<a)
    (he : MatchRay a b u) : GridSpan a b (b+u) (expected a b (b+u)) := by
  obtain ⟨w,k,hw,rfl,hc,hr⟩ := he
  apply lift_plateau ha hw hu hg _ k hr
  rcases hc with h|h
  · exact grid_of_cover (short_strict_of_gap ha hw hu hg) h
  · exact grid_sliced_zero h

/-- On the first representative of an offset, a same-parity matching
ray for the same offset cannot start strictly earlier. Thus this
exact filtered test need only check the two direct gates. -/
theorem match_ray_at_first {a e u t : ℕ} (he : e=a ∨ e=a+1) (hg : u+2<a)
    (hs : 0<slope a e u t)
    (j : ℕ) (hj : j=firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat)
    (hR : expected a (e+2*j) (e+2*j+u)=t+a*j)
    (h : MatchRay a (e+2*j) u) :
    Covers a (e+2*j) (e+2*j+u) ∨ SlicedZero a (e+2*j) (e+2*j+u) := by
  obtain ⟨w,k,hw,hb,hc,hr⟩ := h
  have hw' : w=e+2*(j-k) := by omega
  have hjk : k≤j := by omega
  have H : expected a (e+2*(j-k)) (e+2*(j-k)+u) ≤ t+a*(j-k) := by
    rw [← hw']
    have Hk : a*(j-k)+a*k=a*j := by rw [← Nat.mul_add,Nat.sub_add_cancel hjk]
    omega
  have ht := (tick_rank_iff hg hs).mp H
  rw [← hj] at ht
  rw [show e+2*j=w by omega]
  exact hc

abbrev FilteredAbove (n : ℕ) : Prop :=
  ∀ a u, n<a → 4≤a → 0<u → u+2<a →
    ∀ e t, (e=a ∨ e=a+1) → t≤expected a e (e+u) →
      0 < slope a e u t →
      let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
      let b := e+2*j
      expected a b (b+u)=t+a*j → ¬ Covers a b (b+u) →
        ¬ SlicedZero a b (b+u) → SpanAt a b (b+u)

theorem reduced_above (n : ℕ) : ShortSeedsAbove n ↔ FilteredAbove n := by
  constructor
  · intro g a u hn ha hu hg e t he ht hs j b hR _ _
    exact g a u hn ha hu hg e t he ht hs hR
  · intro H a u hn ha hu hg e t he ht hs j hR
    have hS := short_strict_of_gap ha (show a ≤ e+2*j by omega) hu hg
    by_cases hc : Covers a (e+2*j) (e+2*j+u)
    · exact G59.complex_of_grid (grid_of_cover hS hc)
    by_cases hz : SlicedZero a (e+2*j) (e+2*j+u)
    · exact G59.complex_of_grid (grid_sliced_zero hz)
    exact H a u hn ha hu hg e t he ht hs hR hc hz

#print axioms match_ray
#print axioms match_ray_at_first
#print axioms reduced_above
end RectangularH3.ShortPerfect
