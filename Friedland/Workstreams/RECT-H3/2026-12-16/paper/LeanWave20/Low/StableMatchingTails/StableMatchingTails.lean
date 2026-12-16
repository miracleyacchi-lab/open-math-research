import CriticalLiftG59
import ShortDirectSeeds
import MatchingCovers

/-!
# Last plateau from a balanced matching

The critical-rank offset on a fixed parity class is a non-increasing
integer. Its scaled slope is strictly positive and any downward jump
decreases that slope by a multiple of four. At a matching with slope
at most four, every later width of the same parity is therefore filled
by genuine G59 lifts. No seed at a smaller width is needed.
-/
namespace RectangularH3.SubmissionWave20.StableMatching
open ShortPlateau Boundary.Matching
open scoped Nat

theorem fixed_offset {a e u : ℕ} (he : a ≤ e) (hg : u+2 < a)
    (hs : slope a e u (expected a e (e+u)) ≤ 4) (k : ℕ) :
    expected a (e+2*k) (e+2*k+u) = expected a e (e+u)+a*k := by
  obtain ⟨t,ht,hR,hts⟩ := offset_rank (k:=k) hg he
  have heq : t = expected a e (e+u) := by
    unfold slope at hs hts
    omega
  rw [hR,heq]

theorem stable_seed {a e u : ℕ} (ha : 4 ≤ a) (he : a ≤ e)
    (hu : 0 < u) (hg : u+2 < a) (hs : slope a e u (expected a e (e+u)) ≤ 4)
    (seed : GridSpan a e (e+u) (expected a e (e+u))) {b : ℕ}
    (hb : e ≤ b) (hp : b%2=e%2) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  have span (k : ℕ) : SpanAt a (e+2*k) (e+2*k+u) := by
    induction k with
    | zero => simpa [SpanAt] using G59.complex_of_grid seed
    | succ k ih =>
      have hstep : expected a (e+2*k+2) (e+2*k+2+u) =
          expected a (e+2*k) (e+2*k+u) + a := by
        rw [show e+2*k+2=e+2*(k+1) by omega, fixed_offset he hg hs,
          fixed_offset he hg hs, Nat.mul_add, Nat.mul_one]
        omega
      unfold SpanAt
      rw [show e+2*k.succ=e+2*k+2 by omega,hstep,
        show e+2*k+2+u=e+2*k+u+2 by omega]
      exact G59.short_width_two ha (by omega) (by omega) (by omega) ih
  have h := span ((b-e)/2)
  rw [show e+2*((b-e)/2)=b by omega] at h
  exact grid_of_complex h

/-- A dimension-only sufficient condition for all subsequent widths.
Here t is the number of owners per slice, d the unused first-axis width,
and u is the short third-axis gap. -/
theorem matching_tail {a t d u e b : ℕ}
    (ha : 4 ≤ a) (hdef : a=2*t+d) (hu : 0<u) (hg : u+2<a)
    (he : a ≤ e) (hbal : d*e=t*J a u) (hcost : d*D a u ≤ 4)
    (hb : e ≤ b) (hp : b%2=e%2) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  have hE : a*e=(2*e+J a u)*t := by
    calc
      a*e = 2*t*e+d*e := by rw [hdef]; ring
      _ = (2*e+J a u)*t := by rw [hbal]; ring
  have hN : a+e+(e+u)-2 = 2*e+J a u := by unfold J; omega
  have hpos : 0 < 2*e+J a u := by omega
  have hR : expected a e (e+u) = t*(e+u) := by
    unfold expected
    rw [hN,hE,Nat.mul_assoc]
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hpos).mpr le_rfl
    · exact Nat.le_of_mul_le_mul_left ((ceilDiv_le_iff_le_mul hpos).mp le_rfl) hpos
  have hI : 4*(t*(e+u))+a*D a u = 2*a*e+d*D a u := by
    calc
      4*(t*(e+u))+a*D a u = 4*t*e+2*t*(2*u+D a u)+d*D a u := by
        rw [hdef]; ring
      _ = 4*t*e+2*(t*J a u)+d*D a u := by
        rw [show 2*u+D a u=J a u by unfold D J; omega]; ring
      _ = 2*a*e+d*D a u := by rw [← hbal,hdef]; ring
  have hs : slope a e u (expected a e (e+u)) ≤ 4 := by
    rw [hR]
    have hx := congrArg (fun n : ℕ => (n:ℤ)) hI
    have hy : (d:ℤ)*D a u ≤ 4 := by exact_mod_cast hcost
    push_cast at hx
    unfold slope
    push_cast
    omega
  apply stable_seed ha he hu hg hs _ hb hp
  rw [hR]
  apply grid_of_gate (by omega) (by omega)
  rw [gate_iff_exists (by omega : 0 < e+u)]
  refine ⟨t,by omega,by omega,(Nat.mul_comm _ _).le,?_⟩
  rw [hE,show 2*e+J a u=(e+u)+L a e by unfold J L; omega]
  exact le_of_eq (by ring)

theorem tail_11_5 {b : ℕ} (hb : 70 ≤ b) (hp : b%2=0) :
    GridSpan 11 b (b+5) (expected 11 b (b+5)) :=
  matching_tail (a:=11) (t:=5) (d:=1) (u:=5) (e:=70) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hb hp

#print axioms tail_11_5

theorem tail_11_6 {b : ℕ} (hb : 75 ≤ b) (hp : b%2=1) :
    GridSpan 11 b (b+6) (expected 11 b (b+6)) :=
  matching_tail (a:=11) (t:=5) (d:=1) (u:=6) (e:=75) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hb hp

#print axioms tail_11_6

theorem tail_11_7 {b : ℕ} (hb : 80 ≤ b) (hp : b%2=0) :
    GridSpan 11 b (b+7) (expected 11 b (b+7)) :=
  matching_tail (a:=11) (t:=5) (d:=1) (u:=7) (e:=80) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hb hp

#print axioms tail_11_7

theorem tail_12_8 {b : ℕ} (hb : 45 ≤ b) (hp : b%2=1) :
    GridSpan 12 b (b+8) (expected 12 b (b+8)) :=
  matching_tail (a:=12) (t:=5) (d:=2) (u:=8) (e:=45) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hb hp

#print axioms tail_12_8

#print axioms fixed_offset
#print axioms stable_seed
#print axioms matching_tail
end RectangularH3.SubmissionWave20.StableMatching
