import CriticalLiftG59
import ShortDirectSeeds

/-!
# Endpoint criterion for an exact short-width plateau

For one parity and one short gap, the expected rank can rise by at most
a at every two-width step. If two endpoints attain this rate in total,
every intervening step attains it as well. Thus a single genuine seed
and one endpoint rank equality certify the entire interval; no table
of pointwise rank checks is required.
-/
namespace RectangularH3.SubmissionWave22
open ShortPlateau

theorem rank_from_endpoints {a e u n : ℕ} (hg : u+2<a)
    (hR : expected a (e+2*n) (e+2*n+u)=expected a e (e+u)+a*n)
    {i : ℕ} (hi : i≤n) :
    expected a (e+2*i) (e+2*i+u)=expected a e (e+u)+a*i := by
  have hlo := rank_step_iter (e:=e) hg i
  have hhi := rank_step_iter (e:=e+2*i) hg (n-i)
  have hsum : a*i+a*(n-i)=a*n := by
    rw [←Nat.mul_add,show i+(n-i)=n by omega]
  rw [show e+2*i+2*(n-i)=e+2*n by omega,hR] at hhi
  omega

theorem grid_on_closed_plateau {a e u n b : ℕ} (ha : 4≤a) (he : a≤e)
    (hu : 0<u) (hg : u+2<a) (hb : e≤b) (hB : b≤e+2*n) (hp : b%2=e%2)
    (hR : expected a (e+2*n) (e+2*n+u)=expected a e (e+u)+a*n)
    (seed : GridSpan a e (e+u) (expected a e (e+u))) :
    GridSpan a b (b+u) (expected a b (b+u)) := by
  have hf (i : ℕ) (hi : i≤n) : SpanAt a (e+2*i) (e+2*i+u) := by
    induction i with
    | zero => simpa using G59.complex_of_grid seed
    | succ i ih =>
      have hj : i≤n := by omega
      have hs : expected a (e+2*(i+1)) (e+2*(i+1)+u) =
          expected a (e+2*i) (e+2*i+u)+a := by
        rw [rank_from_endpoints hg hR (show i+1≤n from hi),rank_from_endpoints hg hR hj,
          Nat.mul_add,Nat.mul_one]
        omega
      unfold SpanAt
      change ComplexSpan a (e+2*(i+1)) (e+2*(i+1)+u) _
      rw [hs,show e+2*(i+1)=e+2*i+2 by omega,show e+2*i+2+u=e+2*i+u+2 by omega]
      exact G59.short_width_two ha (by omega) (by omega) (by omega) (ih hj)
  have ht := hf ((b-e)/2) (by omega)
  rw [show e+2*((b-e)/2)=b by omega] at ht
  exact grid_of_complex ht

#print axioms rank_from_endpoints
#print axioms grid_on_closed_plateau
end RectangularH3.SubmissionWave22
