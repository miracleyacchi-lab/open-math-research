import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paper §§3,4.1–4.3: exact scalar budgets of the combined elimination
and the two nonbalanced path choices. These are the arithmetic parts,
not assertions of the structured Kronecker rank theorem. -/
namespace ResearchVerification.Friedland.RectH2.SecondaryArithmetic

theorem quotient_at_least_three (G a t x : ℕ)
    (ha : 0 < a) (hx : x < a) (hG : G=t*a+x)
    (h : 3*a ≤ G) : 3 ≤ t := by
  by_contra! ht
  interval_cases t <;> omega

/-- The failed balanced high/low ratio, with x=2h+e, yields all
ratio and parity bounds needed by the paper's §3 template. -/
theorem template_bounds (h k n w e : ℕ)
    (hk : 1 ≤ k) (_hw : 1 ≤ w) (he : e ≤ 1)
    (hlarge : 11*k < 3*(2*h+e)) (hn : 11*w < 3*n) :
    h > k ∧ 5*k ≤ 3*h ∧ 2*h ≤ 5*(h-k) ∧
    n > 2*w ∧ 2*n ≤ 5*(n-2*w) ∧ w ≤ n-2*w := by
  have H : 5*k ≤ 3*h := by omega
  exact ⟨by omega,H,by omega,by omega,by omega,by omega⟩

/-- HIGH path counts; the total path length and number of paths agree
with the original balanced parameters x=2h+e and y=k. -/
theorem high_counts (t h k e : ℤ) :
    h+e+(h+k)=2*h+e+k ∧
    h*(t+2)+e*(t+1)+(h+k)*t=t*(2*h+e+k)+(2*h+e) := by
  constructor <;> ring

/-- LOW path counts with w=2h+e and z=k. -/
theorem low_counts (t h k e : ℤ) :
    (h+k)+e+h=2*h+e+k ∧
    (h+k)*(t+1)+e*t+h*(t-1)=t*(2*h+e+k)+k := by
  constructor <;> ring

/-- Both unbalanced choices have the same signed secondary dimension
defect as the corresponding balanced pair (after swapping the axes in LOW). -/
theorem secondary_defect (h k n w e : ℤ) :
    (h+k)*n-(h*n+2*h*w+e*w)=k*n-(2*h+e)*w := by ring

/-- The §3 combined rank identity, in signed arithmetic so no
truncated subtraction obscures the dimension calculation. -/
theorem primary_rank_identity (h k n w : ℤ) :
    2*h*w+k*n+min (h*(n-2*w)) ((h-k)*n) =
      min ((h+k)*n) (h*(n+2*w)) := by
  by_cases hh : h*(n-2*w) ≤ (h-k)*n
  · have H : (h+k)*n ≤ h*(n+2*w) := by nlinarith only [hh]
    rw [min_eq_left hh,min_eq_left H]
    ring
  · have hh' : (h-k)*n ≤ h*(n-2*w) := le_of_lt (lt_of_not_ge hh)
    have H : h*(n+2*w) ≤ (h+k)*n := by nlinarith only [hh']
    rw [min_eq_right hh',min_eq_right H]
    ring

/-- The image dimension of the contraction after the primary equations. -/
theorem contraction_dimension (h f N n κ : ℤ)
    (hκ : κ=h*N-f*n) :
    κ-max 0 ((h-1)*N-f*n)=min κ N := by
  have he : (h-1)*N-f*n=κ-N := by nlinarith only [hκ]
  rw [he]
  by_cases H : κ ≤ N
  · rw [max_eq_left (sub_nonpos.mpr H),min_eq_left H,sub_zero]
  · have H' : N ≤ κ := le_of_lt (lt_of_not_ge H)
    rw [max_eq_right (sub_nonneg.mpr H'),min_eq_right H']
    ring

#print axioms quotient_at_least_three
#print axioms template_bounds
#print axioms high_counts
#print axioms low_counts
#print axioms secondary_defect
#print axioms primary_rank_identity
#print axioms contraction_dimension
end ResearchVerification.Friedland.RectH2.SecondaryArithmetic
