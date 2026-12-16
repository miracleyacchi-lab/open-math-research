import LongGateArithmetic32
import DoubleSelector31

namespace RectangularH3.ShortPencil.Steiner.Directed
open RectangularH3.LongGateArithmetic32

theorem expected_mul_lower32 {a b c : ℕ} (ha : 2≤a+b) (hc : 0<c) :
    a*b*c ≤ expected a b c*(c+L a b) := by
  rw [Nat.mul_comm (expected a b c),show c+L a b=a+b+c-2 by unfold L;omega]
  exact (_root_.ceilDiv_le_iff_le_mul (by omega : 0<a+b+c-2)).mp (le_refl (expected a b c))

theorem long_official_iff32 {a b c : ℕ} (ha:4≤a) (hab:a≤b)
    (hc:L a b<c) (hs:c<(a-1)*(b-1)) :
    let r := expected a b c
    Long31 a b c r ↔
      3*(a*b)≤3*r+a*L a b ∧ 3*(a*b*c)+(3*r%c)*L a b≤3*(r*(c+L a b)) := by
  dsimp only
  have eq : (a-1)*(b-1)+a+b=a*b+1 := by
    have ha' : a=(a-1)+1 := by omega
    have hb' : b=(b-1)+1 := by omega
    generalize a-1=x at *
    generalize b-1=y at *
    rw [ha',hb']
    ring
  have hsize : c+L a b≤a*b := by unfold L; omega
  have hh := RectangularH3.LongGateArithmetic32.gate_iff (a:=a) (N:=a*b) (r:=expected a b c)
    (by omega : 3≤a) (by omega : 0<c) hsize (expected_mul_lower32 (a:=a) (b:=b) (by omega : 2≤a+b) (by omega : 0<c))
  simpa only [Long31,cap,hab,hc,true_and] using hh

theorem long_span_mod32 {a b c : ℕ} (ha:4≤a) (hab:a≤b)
    (hc:L a b<c) (hs:c<(a-1)*(b-1))
    (hwide:3*b≤c+L a b)
    (hm:3*(a*b*c)+(3*expected a b c%c)*L a b≤3*(expected a b c*(c+L a b))) :
    GridSpan a b c (expected a b c) := by
  have hb := cap_free (a:=a) (r:=expected a b c)
    (by omega : 0<c) hwide (expected_mul_lower32 (a:=a) (b:=b) (by omega : 2≤a+b) (by omega : 0<c))
  exact certified_grid31 (.inr (.inl ((long_official_iff32 ha hab hc hs).mpr ⟨hb,hm⟩)))

#print axioms expected_mul_lower32
#print axioms long_official_iff32
#print axioms long_span_mod32
end RectangularH3.ShortPencil.Steiner.Directed
