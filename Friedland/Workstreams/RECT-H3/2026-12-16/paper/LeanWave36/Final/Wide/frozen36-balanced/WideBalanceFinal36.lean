import WideBalanced36
import WideGeneral36

/-! Beyond s²≤q. The exact allocation test is simply
q mod s ≤ floor(q/s)+1. For s≥2 a linear number of columns in q
suffices at every fixed first axis. -/
namespace RectangularH3.Wide29
open Split26
variable {a b c d q s k : ℕ}

theorem balanced_hinge (hd : 2≤d) (hs : 1≤s) (hsd : s≤d)
    (hq : s+2≤q) (hmod : q%s≤q/s+1) :
    ∃ y : ℕ, (q*(d+2)-(q+s))*(d*(q-1))=(q+s)*(d+2-2)+q*(q+s+y) ∧
      NatRealized (d+2) q (d*(q-1)) (q+s) 0 y 0 := by
  obtain ⟨n,m,t,hn,hm,ht,hr,hu,h⟩ := balanced_tile hs hq hmod
  obtain ⟨y,g⟩ := ribbon_piece (by omega : 1≤d) hn hr (balanced_room hd hsd hn h)
  rcases hu with ht₀|hu
  · subst t
    rw [Nat.zero_mul,Nat.add_zero] at ht
    rw [Nat.add_zero] at hm
    subst m
    have he := ht
    rw [Nat.add_mul,Nat.one_mul] at he
    have hj : (s+1)*(q-s*n)=q+s := by
      rw [show q-s*n=n+1 by omega,Nat.mul_succ,ht]
      omega
    have G := g.times (s+1) hj.le
    have hw : (s+1)*(d*n)=d*(q-1) := by rw [←ht];ring
    rw [hw,hj] at G
    exact ⟨_,G.finish⟩
  have hc' : q≤s*(n+1)+(n+1)+s+1 := by rw [Nat.mul_succ];omega
  obtain ⟨z,f⟩ := ribbon_piece (by omega : 1≤d) (by omega : 1≤n+1) hu
    (balanced_room hd hsd (by omega) hc')
  have hj := ribbon_tally hs hq hm ht hu
  have G := (g.times m (by omega)).add (f.times t (by omega)) hj.le
  have hw : m*(d*n)+t*(d*(n+1))=d*(q-1) := by rw [←ht];ring
  rw [hj,hw] at G
  exact ⟨_,G.finish⟩

theorem balanced_critical (H : Strict a b c) (hd : 2≤d)
    (hs : 1≤s) (hsd : s≤d) (hq : s+2≤q) (hmod : q%s≤q/s+1)
    (ha : a=d+2+q*k) (hw : d*(q-1)≤b)
    (hc : q∣c) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  have g := ribbon_lift_of hd hs hq (balanced_hinge hd hs hsd hq hmod) k
  rw [←ha] at g
  exact excess_at H hq (by omega) hw g hc hr

/-- No relation between q and a is needed. Every fixed a≥4 and
s≤a−2 admits arbitrarily large q. -/
theorem linear_width (H : Strict a b c) (hs : 1≤s) (hsa : s+2≤a)
    (hq : s+2≤q) (hmod : q%s≤q/s+1)
    (hw : (a-2)*(q-1)≤b) (hc : q∣c) (hr : q*expected a b c=(q+s)*c) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  exact balanced_critical (k:=0) H (by omega) hs (by omega) hq hmod
    (by rw [Nat.mul_zero];omega) hw hc hr

#print axioms balanced_hinge
#print axioms balanced_critical
#print axioms linear_width
end RectangularH3.Wide29
