import Mathlib

/-! Arithmetic exclusion of the six-width/eight-mark overmark boundary.
No finite schedules or geometric rank certificates are imported. -/
namespace ResearchVerification.Friedland.SquareH2.HeadGap

open scoped BigOperators

/-- Sum the actual adjacent carry inequalities. -/
theorem tail_budget (n : ℕ) (k S : ℕ → ℤ) (v L : ℤ)
    (h : ∀ i : ℕ, i<n → 2*v+S i ≤ k i*L+S (i+1)) :
    2*(n:ℤ)*v+S 0 ≤ (∑ i ∈ Finset.range n,k i)*L+S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hq := h n (by omega)
    rw [Finset.sum_range_succ,Nat.cast_succ]
    nlinarith only [hp,hq]

/-- The head is not allowed to spend more than the total rank budget
after every pair block has received its necessary capacity.
The hypotheses are the exact ceiling inequalities and the summed
pair carry inequality; no hypothesis on a chosen finite schedule. -/
theorem head_gap (a m r k : ℤ)
    (ha : 6 ≤ a) (ham : a ≤ m) (hr : 0 ≤ r)
    (hrlow : a*m*m ≤ (a+2*m-2)*r)
    (hrhigh : (a+2*m-2)*r < a*m*m+(a+2*m-2))
    (hbudget : k*(2*m-2) ≤ r*(2*m-2)-(a-3)*(m*m-r)) :
    a-5 ≤ 3*m-2*k := by
  have h3 : a*m ≤ 3*r := by
    by_contra! hh
    have hm : 0 < m := by omega
    have hD : a+2*m-2 ≤ 3*m := by omega
    have hmul := mul_le_mul_of_nonneg_right hD hr
    have hstrict := mul_lt_mul_of_pos_right hh hm
    nlinarith only [hrlow,hmul,hstrict]
  have hb : 3*r-3*m-((a+2*m-2)*r-a*m*m) ≤
      (3*m-2*k)*(m-1) := by
    nlinarith only [hbudget]
  have hm4 : 0 < m - 4 := by omega
  have hg : (a-6)*(m-1)<(3*m-2*k)*(m-1) := by
    nlinarith only [h3,hb,hrhigh,hm4]
  by_contra! hh
  have hp : 3*m-2*k ≤ a-6 := by omega
  exact (not_le_of_gt hg) (mul_le_mul_of_nonneg_right hp (by omega))

/-- A complete chain with one triple head and n pair blocks supplies
the required bound. The tail starts at the outgoing head carry;
its terminal carry is zero. -/
theorem head_gap_of_chain (n : ℕ) (m r k : ℤ) (marks carry : ℕ → ℤ)
    (ha : 15 ≤ 2*(n:ℤ)+3) (ham : 2*(n:ℤ)+3 ≤ m)
    (hr : 0≤r)
    (hrlow : (2*(n:ℤ)+3)*m*m ≤ (2*(n:ℤ)+3+2*m-2)*r)
    (hrhigh : (2*(n:ℤ)+3+2*m-2)*r <
      (2*(n:ℤ)+3)*m*m+(2*(n:ℤ)+3+2*m-2))
    (htotal : k+(∑ i ∈ Finset.range n,marks i)=r)
    (hstart : 0≤carry 0) (hend : carry n=0)
    (h : ∀ i<n, 2*(m*m-r)+carry i ≤ marks i*(2*m-2)+carry (i+1)) :
    3*m-2*k ≥ 2*(n:ℤ)-2 := by
  have ht := tail_budget n marks carry (m*m-r) (2*m-2) h
  rw [hend,add_zero] at ht
  have hm := congrArg (fun x : ℤ => x*(2*m-2)) htotal
  have hb : k*(2*m-2) ≤
      r*(2*m-2)-(2*(n:ℤ)+3-3)*(m*m-r) := by
    nlinarith only [ht,hm,hstart]
  have hg := head_gap (2*(n:ℤ)+3) m r k
    (by omega) ham hr hrlow hrhigh hb
  omega

#print axioms tail_budget
#print axioms head_gap
#print axioms head_gap_of_chain
end ResearchVerification.Friedland.SquareH2.HeadGap
