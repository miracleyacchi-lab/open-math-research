import UnitUpperMulVec1828
import Mathlib.Data.Fin.Basic

namespace RectangularH3.D8Coordinate

def key8Marks1828 {n : Nat} (i : Fin n × Fin 8) : Nat :=
  8*i.1.val+i.2.val

theorem key8Marks_injective1828 {n : Nat} :
    Function.Injective (@key8Marks1828 n) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ h
  change 8*a.val+b.val=8*c.val+e.val at h
  have hb := b.isLt
  have he := e.isLt
  have hac : a.val = c.val := by omega
  have hbe : b.val = e.val := by omega
  exact Prod.ext (Fin.ext hac) (Fin.ext hbe)

theorem needed_col_mark_le1828 {n : Nat} (i j : Fin n × Fin 8)
    (h : key8Marks1828 j ≤ key8Marks1828 i) : j.1 ≤ i.1 := by
  change 8*j.1.val+j.2.val ≤ 8*i.1.val+i.2.val at h
  change j.1.val ≤ i.1.val
  have hi := i.2.isLt
  omega

theorem prior_mark_col_lt1828 {n : Nat} (i j : Fin n × Fin 8)
    (h : j.1 < i.1) : key8Marks1828 j < key8Marks1828 i := by
  change j.1.val < i.1.val at h
  change 8*j.1.val+j.2.val < 8*i.1.val+i.2.val
  have hj := j.2.isLt
  omega

theorem rounded_prefix_covers_needed_mark1828 {n stop : Nat} (i j : Fin n × Fin 8)
    (hi : key8Marks1828 i < stop) (h : key8Marks1828 j ≤ key8Marks1828 i) :
    j.1.val < (stop+7)/8 := by
  change 8*i.1.val+i.2.val < stop at hi
  change 8*j.1.val+j.2.val ≤ 8*i.1.val+i.2.val at h
  omega

#print axioms rounded_prefix_covers_needed_mark1828
end RectangularH3.D8Coordinate
