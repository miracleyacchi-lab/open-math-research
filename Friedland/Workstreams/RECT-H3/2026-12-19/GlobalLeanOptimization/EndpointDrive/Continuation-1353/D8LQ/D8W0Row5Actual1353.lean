import D8FirstWindowPhysicalRow1248
import D8W0SavedQN1331

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix D8WidePair1139
open scoped Matrix
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev cap := case3aD8Cap1104

/-- Fixed-column order: 49 pinned pivot columns, then seven free columns.
The QN certificate stores the negative of the free-column block. -/
def w0SavedRow5Split1353 (s : Fin 7) (f : E) : F :=
  if h : 8*s.val+f.val < 49 then
    (D8W0SavedQN1331.A 5 ⟨8*s.val+f.val,h⟩ : F)
  else
    - (D8W0SavedQN1331.R 5 ⟨8*s.val+f.val-49, by
      have hs := s.isLt
      have hf := f.isLt
      change f.val < 8 at hf
      omega⟩ : F)

private theorem saved_row5_same_split : ∀ (s : Fin 7) (f : E),
    (savedFirstWindow5_1248 s f : F) = w0SavedRow5Split1353 s f := by
  decide +kernel

theorem actual_w0_row5_same_pivot_and_free1353 (s : Fin 7) (f : E) :
    case3aD8Test1104 pairBasis 0
      (bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
        (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
        (firstProbe1248 s f)) 5 = w0SavedRow5Split1353 s f :=
  (firstWindow_phys_row5_1248 s f).trans (saved_row5_same_split s f)

#print axioms actual_w0_row5_same_pivot_and_free1353
end RectangularH3.LowDeficit.BAND.D8Terminal
