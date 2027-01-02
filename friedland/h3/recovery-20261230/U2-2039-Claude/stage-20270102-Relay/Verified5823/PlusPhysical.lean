import PlusGlobal
import PlusArithmetic
import MultiPhysical
namespace RectangularH3.PlusPlane
open HalfPlane (restrict_last swap_expected)
open DotFiniteNarrow2039
set_option Elab.async false
set_option maxHeartbeats 5500000

theorem grid {s B c m e : ℕ} (h : MultiPlane.Range s B m)
    (k : (2*B-m)*c ≤ m*(2*s+B-2)+2*e) :
    GridSpan (2*s) B c (s*m+e) := by
  obtain ⟨q,R,K,l,hs,hq,hR,hb,hl,hB,hm,le,hu,hn,hc⟩ := top h k
  exact restrict_last le (EvenDivisor.underfill_plus (u:=e) hs hq hR hb hl hB hm rfl hu hn hc)

theorem axis_span {a b c r:ℕ} (h:axis a b c r=true) : GridSpan a b c r := by
  obtain ⟨s,m,u,rfl,rfl,r,k⟩ := unpack h
  exact grid r k

theorem sound {a b c:ℕ} (h:check a b c=true) :
    GridSpan a b c (expected a b c) := by
  rcases Bool.or_eq_true_iff.mp h with i|i
  · exact axis_span i
  exact fbHalfDiv_grid_swap_axes2039 (axis_span i)

theorem extends_axis {a b c:ℕ} (h : MultiPlane.axis a b (expected a b c)=true) :
    axis a b c (expected a b c)=true := by
  obtain ⟨s,m,rfl,eq,R⟩ := MultiPlane.unpack h
  have bd := MultiPlane.budget R eq
  have hs : 0<s := lt_of_lt_of_le (Nat.succ_pos _) R.2.2
  have s2 : 2*s/2=s := Nat.mul_div_cancel_left _ (by decide)
  have md : s*m%s=0 := by exact Nat.mul_mod_right s m
  unfold axis
  dsimp only
  rw [eq,s2,Nat.mul_div_cancel_left _ hs,md]
  exact decide_eq_true ⟨rfl,R.1,R.2.1,R.2.2,by simpa using bd⟩

theorem extends_check {a b c:ℕ} (h:MultiPlane.check a b c=true) : check a b c=true := by
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp h with ha|hb
  · exact .inl (extends_axis ha)
  right
  rw [swap_expected] at hb ⊢
  exact extends_axis hb

#print axioms grid
#print axioms sound
#print axioms extends_check
end RectangularH3.PlusPlane
