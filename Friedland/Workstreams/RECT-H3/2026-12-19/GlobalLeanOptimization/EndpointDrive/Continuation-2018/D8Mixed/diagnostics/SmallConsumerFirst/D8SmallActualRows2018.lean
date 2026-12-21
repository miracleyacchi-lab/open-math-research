import D8UpperActualConsumers1828
import UnitUpperD8Marks1828
import D8ActualGridConsumer1624

namespace RectangularH3.D8Coordinate.Small1552
open Gale Matrix
open scoped BigOperators

/-- At one actual physical row only the diagonal and lower cells matter.
The row is still one fixed vector over all requested cells. -/
def SmallRowReady2018 (i : Fin 96) : Prop :=
  ∃ u : Dt × Qt → GaleF1422, ∀ t : Ot, ∀ k : Gt, 8*t.val+k.val ≤ i.val →
    (∑ l : Dt × Qt, u l * donorReduced1522 L H pi eta l (t,k)) =
      if 8*t.val+k.val=i.val then 1 else 0

theorem small_fixed_of_all_rows2018 (h : ∀ i, SmallRowReady2018 i) :
    Function.Injective (galeReduced1422 RectangularH3.Case3aD8Gale.L2
      RectangularH3.D8Arm1552.smallH1624).mulVec := by
  classical
  change Function.Injective (galeReduced1422 L H).mulVec
  have reads (i : Ot × Gt) : ∃ u : Dt × Qt → GaleF1422, ∀ j : Ot × Gt,
      lexKey1828 j ≤ lexKey1828 i →
      (∑ l : Dt × Qt, u l * donorReduced1522 L H pi eta l j) = if i=j then 1 else 0 := by
    have hi : lexKey1828 i < 96 := by
      have := i.1.isLt
      have := i.2.isLt
      unfold lexKey1828
      omega
    obtain ⟨u,hu⟩ := h ⟨lexKey1828 i,hi⟩
    refine ⟨u,?_⟩
    rintro ⟨t,k⟩ hj
    refine (hu t k hj).trans ?_
    have hkey : 8*t.val+k.val = lexKey1828 i ↔ i=(t,k) := by
      constructor
      · intro hn
        exact key8Marks_injective1828 hn.symm
      · intro hn
        rw [hn]
        rfl
    rw [if_congr hkey (fun _ => rfl) (fun _ => rfl)]
  choose U hU using reads
  exact smallGale_injective_of_lower_cells1828 (Matrix.of U) hU

#print axioms small_fixed_of_all_rows2018
end RectangularH3.D8Coordinate.Small1552
