import OverlapChart74ce0024407a287129e289a9Block0
import OverlapChart74ce0024407a287129e289a9Block1
import OverlapChart74ce0024407a287129e289a9Block2
import OverlapChart74ce0024407a287129e289a9Block3
import OverlapChart74ce0024407a287129e289a9Block4
import OverlapChart74ce0024407a287129e289a9Block5
import OverlapChart74ce0024407a287129e289a9Block6
import OverlapChart74ce0024407a287129e289a9Block7
import OverlapChart74ce0024407a287129e289a9Block8
import OverlapChart74ce0024407a287129e289a9Block9
import OverlapChart74ce0024407a287129e289a9Block10

namespace RectangularH3.SmallWide.Split188.OverlapChart74ce0024407a287129e289a9
open Matrix RectangularH3.SmallWide.Split186 RectangularH3.SmallWide.RepChart153

theorem inverseCheck : ∀ i j : Fin 42,
    mulPackedOverlap196 42 pivot inv i.val j.val = if i = j then 1 else 0 := by
  intro i j
  have h : i.val/4 < 11 := by have := i.isLt; omega
  have all (t : Fin 11) : ∀ i : Fin 42, i.val/4 = t.val → ∀ j : Fin 42,
    mulPackedOverlap196 42 pivot inv i.val j.val = if i = j then 1 else 0 := by
    fin_cases t
    · exact inverse0
    · exact inverse1
    · exact inverse2
    · exact inverse3
    · exact inverse4
    · exact inverse5
    · exact inverse6
    · exact inverse7
    · exact inverse8
    · exact inverse9
    · exact inverse10
  exact all ⟨i.val/4,h⟩ i rfl j

theorem normalCheck : ∀ i : Fin 42, ∀ j : Fin 29,
    (mulPackedOverlap196 42 pivot upper i.val j.val + rest.digit i.val j.val) % 65521 = 0 := by
  intro i j
  have h : i.val/4 < 11 := by have := i.isLt; omega
  have all (t : Fin 11) : ∀ i : Fin 42, i.val/4 = t.val → ∀ j : Fin 29,
    (mulPackedOverlap196 42 pivot upper i.val j.val + rest.digit i.val j.val) % 65521 = 0 := by
    fin_cases t
    · exact normal0
    · exact normal1
    · exact normal2
    · exact normal3
    · exact normal4
    · exact normal5
    · exact normal6
    · exact normal7
    · exact normal8
    · exact normal9
    · exact normal10
  exact all ⟨i.val/4,h⟩ i rfl j

def bound {n : ℕ} (A : Matrix (Fin 42) (Fin n) Q) (e : Fin n ≃ Fin 42 ⊕ Fin 29)
    (p : pivotLeft A e = pivot.matrix) (b : pivotRight A e = rest.matrix) :
    CheckedNormalizedChart194 A e :=
  normalizePackedOverlap196 A e pivot upper rest inv normalCheck inverseCheck p b

#print axioms bound
end RectangularH3.SmallWide.Split188.OverlapChart74ce0024407a287129e289a9
