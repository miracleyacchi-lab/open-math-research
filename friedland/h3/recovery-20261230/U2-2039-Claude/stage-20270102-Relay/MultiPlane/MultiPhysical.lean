import MultiGlobal
import MultiArithmetic
import HalfPlanePhysical
namespace RectangularH3.MultiPlane
open RectangularH3.DotFiniteNarrow2039
open HalfPlane (restrict_last swap_expected)
set_option Elab.async false
set_option maxHeartbeats 7000000
theorem of_budget {s B m c : ℕ} (r : Range s B m)
    (hc : (2*B-m)*c ≤ m*(2*s+B-2)) : GridSpan (2*s) B c (s*m) := by
  obtain ⟨q,R,K,l,hs,hq,hR,hB1,hl,hB,hm,le,hu,hn,hb⟩:=top r hc
  exact restrict_last le (EvenDivisor.underfill_multi hs hq hR hB1 hl hB hm rfl hu hn hb)

theorem for_rank {s B m c : ℕ} (r : Range s B m)
    (e : expected (2*s) B c=s*m) : GridSpan (2*s) B c (expected (2*s) B c) := by
  rw [e]
  exact of_budget r (budget r e)

theorem of_axis {a b c : ℕ} (h : axis a b (expected a b c)=true) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨s,m,rfl,e,r⟩:=unpack h
  exact for_rank r e

theorem sound {a b c : ℕ} (h : check a b c=true) :
    GridSpan a b c (expected a b c) := by
  rcases Bool.or_eq_true_iff.mp h with w|w
  · exact of_axis w
  · rw [swap_expected] at w ⊢
    exact fbHalfDiv_grid_swap_axes2039 (of_axis w)

theorem previous_upper : GridSpan 8 20000 33343 100000 := by
  have e : expected 8 20000 33343=100000 := by decide +kernel
  rw [←e]
  exact sound central_hit

#print axioms of_budget
#print axioms for_rank
#print axioms sound
#print axioms previous_upper
theorem first : GridSpan 16 17 119 216 := by
  have h:=sound (a:=16) (b:=17) (c:=119) (by decide +kernel)
  rwa [show expected 16 17 119 = 216 by decide +kernel] at h
theorem second : GridSpan 16 18 132 232 := by
  have h:=sound (a:=16) (b:=18) (c:=132) (by decide +kernel)
  rwa [show expected 16 18 132 = 232 by decide +kernel] at h
#print axioms first
#print axioms second
end RectangularH3.MultiPlane
