import WideHinge36
import WideExcess36
import WideBackFinal30

/-! Unbounded denominators, marks and first axes. The only width test
is payment for one explicit chart, not for a residue table or a
formally unproved geometric hypothesis. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c q s n w : ℕ}
open Split26

theorem excess_volume (ha : 4≤a) (hq : s+2≤q) (hsa : s+2≤a)
    (hw : w≤b)
    (seed : ∃ y : ℕ, (q*a-(q+s))*w=(q+s)*(a-2)+q*(q+s+y) ∧
      NatRealized a q w (q+s) 0 y 0) (hn : 0<n)
    (hv : a*(q*n)*b≤(a+q*n-2+b)*((q+s)*n)) :
    GridSpan a (q*n) b ((q+s)*n) := by
  obtain ⟨y,he,g⟩ := seed
  have hp : q+s≤q*a := by
    have := Nat.mul_le_mul_left q (show 2≤a by omega)
    omega
  have h := upper_ratio hn (Nat.sub_add_cancel hp) hv
  apply excess_grid (by omega) hsa hw he g
  exact h.trans_eq (by rw [show a+q*n-2=a-2+q*n by omega];ring)

theorem excess_at (H : Strict a b c) (hq : s+2≤q)
    (hsa : s+2≤a) (hw : w≤b)
    (seed : ∃ y : ℕ, (q*a-(q+s))*w=(q+s)*(a-2)+q*(q+s+y) ∧
      NatRealized a q w (q+s) 0 y 0)
    (hd : q∣c) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨n,hn⟩ := hd
  have h : expected a b c=(q+s)*n :=
    Nat.eq_of_mul_eq_mul_left (show 0<q by omega)
      (by rw [hr,Nat.mul_left_comm q (q+s),←hn])
  have ha := H.first
  have hv : a*c*b≤(a+c-2+b)*expected a b c := by
    rw [Nat.mul_right_comm,show a+c-2+b=a+b+c-2 by omega]
    exact (ceiling_bounds H).2.2.1
  have hc := H.ordered₂
  have hn' : 0<n := by
    by_contra! hzero
    rw [show n=0 by omega,Nat.mul_zero] at hn
    omega
  apply Boundary.Matching.swap_last
  rw [h,hn] at hv ⊢
  exact excess_volume ha hq hsa hw seed hn' hv

theorem ribbon_volume (ha : 4≤a) (hs : 1≤s) (hq : s+2≤q) (hsa : s+2≤a)
    (hsq : s*s≤q) (hw : (2+(a-4)%q)*(q-1)≤b) (hn : 0<n)
    (hv : a*(q*n)*b≤(a+q*n-2+b)*((q+s)*n)) :
    GridSpan a (q*n) b ((q+s)*n) :=
  excess_volume ha hq hsa hw (ribbon_anchor ha hs hq hsq) hn hv

theorem ribbon_critical (H : Strict a b c) (hs : 1≤s) (hq : s+2≤q)
    (hsa : s+2≤a) (hsq : s*s≤q) (hw : (2+(a-4)%q)*(q-1)≤b)
    (hd : q∣c) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) :=
  excess_at H hq hsa hw (ribbon_anchor H.first hs hq hsq) hd hr

theorem ribbon_reduced (H : Strict a b c) (hs : 1≤s) (hq : s+2≤q)
    (hsa : s+2≤a) (hsq : s*s≤q) (hw : (2+(a-4)%q)*(q-1)≤b)
    (hcop : Nat.Coprime q s) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  have h : q∣s*c := by
    refine ⟨expected a b c-c,?_⟩
    rw [Nat.mul_sub,hr,Nat.add_mul,Nat.add_sub_cancel_left]
  exact ribbon_critical H hs hq hsa hsq hw (hcop.dvd_of_dvd_mul_left h) hr

theorem excess_one (H : Strict a b c) (hq : 3≤q)
    (hw : (2+(a-4)%q)*(q-1)≤b)
    (hr : q*expected a b c=(q+1)*c) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  exact ribbon_reduced H (by decide) hq (by omega) (by omega)
    hw (Nat.coprime_one_right _) hr

theorem simple_excess (H : Strict a b c) (hq : 3≤q) (hb : q*q-1≤b)
    (hr : q*expected a b c=(q+1)*c) :
    GridSpan a b c (expected a b c) := by
  have hm := Nat.mod_lt (a-4) (show 0<q by omega)
  have ht : (q+1)*(q-1)+1=q*q := by
    calc
      _ = (q-1+1)*(q-1+1) := by rw [show q+1=q-1+2 by omega];ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1≤q by omega)]
  exact excess_one H hq ((Nat.mul_le_mul_right (q-1) (show 2+(a-4)%q≤q+1 by omega)).trans
    (by omega)) hr

#print axioms excess_volume
#print axioms excess_at
#print axioms ribbon_volume
#print axioms ribbon_critical
#print axioms ribbon_reduced
#print axioms excess_one
#print axioms simple_excess
end RectangularH3.Wide29
