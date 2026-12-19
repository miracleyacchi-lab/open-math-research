import CoreFanHigherActualShape350
import CoreFanPhysicalCellTest387
import CoreFanContactBounds279
import CoreFanFoldedHigh277

namespace RectangularH3.FortyEight.SmallWide

/-- Use every canonical record cell exactly once. On the actual high
width branch, both the retained-cell budget and the scalar fee follow
from the known higher format bounds. -/
theorem canonical_high_cell_cost601 {a b c q d w g : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b+
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉)
    (hh : (deficit a b c+(b-(q+2))-1)/(b-(q+2))=q+1)
    (hd : d+1=b-(q+2)) (hw : w<L a b)
    (hHigh : b-(q+2)<L a b-w)
    (mark : Fin (q+2) ↪ Fin (2*q+1)) :
    Fintype.card (PhysicalMixedCell387 mark (a-(2*q+1)) (d+1))=(q+2)*(L a b-(q+2)+1) ∧
    (q+2)≤L a b-w ∧
    coreFanFee276 a b c w g ((q+2)*(L a b-w-(q+2)+1)*g) := by
  have hhShape := fan_actual_higher_shape350 s ha hA hb hc he hq hh
  dsimp only at hhShape
  obtain ⟨_,hqU,_,_,_,_,_,_,_,hp,_⟩ := hhShape
  have hkb : q+2≤b := by omega
  have ht : b-(q+2)+1≤L a b-w := by omega
  have hDim : 2*q+1+(a-(2*q+1))+(d+1)-1 = L a b-(q+2)+1 := by
    unfold L
    omega
  have hCard := fan_folded_cell_count277 (s:=a-(2*q+1)) (B:=d+1) mark (by omega)
  change Fintype.card (PhysicalMixedCell387 mark (a-(2*q+1)) (d+1)) =
    (q+2)*(2*q+1+(a-(2*q+1))+(d+1)-1) at hCard
  rw [hDim] at hCard
  refine ⟨hCard,by omega,?_⟩
  apply coreFan_high_fee279 (by omega) (by omega) (by omega) (by omega) ht hw hkb
  rw [← hq]
  norm_num

#print axioms canonical_high_cell_cost601
end RectangularH3.FortyEight.SmallWide
