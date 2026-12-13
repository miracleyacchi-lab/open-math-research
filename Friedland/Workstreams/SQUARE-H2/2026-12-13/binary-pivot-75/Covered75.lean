import Fixed75
import Pointwise
namespace ResearchVerification.Friedland.SquareH2.Covered75
open SquareWidthAnchors Fixed75
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def chosen : Array ℕ := #[4,6,7,8,9,10,11,12,13,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37]
def exception (i : Fin 32) : ℕ × ℕ :=
  ClosedAxes.gap ⟨(chosen[i.val]?.getD 0)%38,Nat.mod_lt _ (by decide)⟩

theorem marked : ∀ j : Fin 37, ∀ i : Fin 75,
    SquareOfficial.Used (SquareOfficial.exception j).1 (SquareOfficial.exception j).2 (Fixed75.pick i) →
      ∃ k,exception k=SquareOfficial.exception j := by
  unfold SquareOfficial.Used Trim.Uses
  decide +kernel

theorem above13 (a m : ℕ) (ha : 14 ≤ a) (hm : a ≤ m)
    (h : ∀ j,exception j≠(a,m)) : BoundedSquare a m := by
  by_cases hb : ∀ j,SquareOfficial.exception j≠(a,m)
  · exact SquareOfficial.above13 a m ha hm hb
  push Not at hb
  obtain ⟨j,hj⟩ := hb
  apply Fixed75.for_width a m (by omega) hm
  intro i hi
  have he := marked j i
  rw [hj] at he
  obtain ⟨k,hk⟩ := he hi
  exact (h k hk).elim

theorem exact_of_mixed (H : ∀ j, BoundedSquare (Fixed75.pair j).1 (Fixed75.pair j).2 ∨
    ∃ len,0 < len ∧ RowBands.PointChecks
      (DiagonalStack.Frozen.atIndex (RowBands.index (Fixed75.pick j))) len) : SquareOfficial.H2 := by
  apply Fixed75.exact_iff.mpr
  intro j
  rcases H j with h|⟨len,hl,h⟩
  · exact h
  · exact RowBands.one _ len hl ((RowBands.point_checks _ _).mp h)

theorem tests : (∑ j,(RowBands.localCount (Fixed75.pick j)+1))=
    325 := by
  rw [Finset.sum_add_distrib,Fixed75.totals.1]
  simp
end ResearchVerification.Friedland.SquareH2.Covered75
