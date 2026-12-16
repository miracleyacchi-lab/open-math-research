import ShortDirectSeeds

namespace RectangularH3.ShortPlateau
open scoped Nat

/-- Positive numerator of the limiting offset; arithmetic remains exact
inside naturals and signed integers. -/
def limitingNumerator (a e u : ℕ) : ℕ := a*(2*e-D a u)

def limitingOffset (a e u : ℕ) : ℕ := limitingNumerator a e u/4+1

def limitingSlope (a e u : ℕ) : ℕ := 4-limitingNumerator a e u%4

def lastTick (a e u : ℕ) : ℕ :=
  firstTick (a*D a u*J a u) (2*e+J a u) (limitingSlope a e u)

theorem slope_eq_limiting {a e u : ℕ} (he : a≤e) (t : ℕ) :
    slope a e u t=4*(t:ℤ)-limitingNumerator a e u := by
  have hD : D a u≤2*e := by unfold D; omega
  have hf : ((2*e-D a u:ℕ):ℤ)=2*(e:ℤ)-D a u := by omega
  unfold slope limitingNumerator
  push_cast
  rw [hf]
  ring

theorem limitingSlope_pos (a e u : ℕ) : 0<limitingSlope a e u := by
  unfold limitingSlope
  omega

theorem slope_at_limit {a e u : ℕ} (he : a≤e) :
    slope a e u (limitingOffset a e u) = (limitingSlope a e u:ℤ) := by
  rw [slope_eq_limiting he]
  unfold limitingOffset limitingSlope
  omega

theorem offset_never_below_limit {a e u : ℕ} (hu : u+2<a) (he : a≤e) (k : ℕ) :
    limitingOffset a e u + a*k ≤ expected a (e+2*k) (e+2*k+u) := by
  by_contra! H
  let t := limitingNumerator a e u/4
  have H' : expected a (e+2*k) (e+2*k+u) ≤ t+a*k := by
    unfold limitingOffset at H
    dsimp only [t]
    omega
  have hW := (expected_le_iff _ _ _ _ hu).1 H'
  rw [offset_shift,slope_eq_limiting he] at hW
  have hnon : 4*(t:ℤ)-limitingNumerator a e u≤0 := by dsimp [t]; omega
  have hprod : width a (e+2*k) u*(4*(t:ℤ)-limitingNumerator a e u)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (width_pos hu).le hnon
  have hw : 0<weight a u := weight_pos hu
  omega

/-- The limiting offset first occurs at exactly this tick, even when
the limiting numerator is divisible by four. -/
theorem limiting_offset_iff {a e u : ℕ} (hu : u+2<a) (he : a≤e) (k : ℕ) :
    expected a (e+2*k) (e+2*k+u)=limitingOffset a e u+a*k ↔ lastTick a e u≤k := by
  have hs := slope_at_limit (u:=u) he
  have hp : 0<slope a e u (limitingOffset a e u) := by rw [hs]; exact_mod_cast limitingSlope_pos a e u
  have hT := tick_rank_iff (k:=k) hu hp
  rw [hs,Int.toNat_natCast] at hT
  have hmin := offset_never_below_limit hu he k
  exact (eq_iff_le_not_lt.trans (by
    constructor
    · intro H
      exact H.1
    · intro H
      exact ⟨H,not_lt_of_ge hmin⟩)).trans hT

/-- Every genuine first-width seed on this parity line occurs no later
than the first occurrence of the limiting offset. -/
theorem lastTick_maximal {a e u t : ℕ} (hu : u+2<a) (he : a≤e)
    (hs : 0<slope a e u t)
    (h :
      let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
      expected a (e+2*j) (e+2*j+u)=t+a*j) :
    firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat≤lastTick a e u := by
  let j := firstTick (a*D a u*J a u) (2*e+J a u) (slope a e u t).toNat
  have H : limitingOffset a e u+a*j≤t+a*j := by rw [← h]; exact offset_never_below_limit hu he j
  have ht : limitingOffset a e u≤t := by omega
  have hmin := (limiting_offset_iff hu he (lastTick a e u)).2 le_rfl
  apply (tick_rank_iff hu hs).1
  rw [hmin]
  omega

#print axioms limiting_offset_iff
#print axioms lastTick_maximal
end RectangularH3.ShortPlateau
