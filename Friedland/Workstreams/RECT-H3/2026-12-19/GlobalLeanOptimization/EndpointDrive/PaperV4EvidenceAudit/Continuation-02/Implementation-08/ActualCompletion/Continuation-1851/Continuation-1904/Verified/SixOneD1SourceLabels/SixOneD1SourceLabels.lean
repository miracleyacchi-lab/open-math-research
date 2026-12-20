import SixOneActualRemovedLabels
namespace RectangularH3.FirstAxes.SixOne
def actualD1SourceLabelEmbed (k s : ℕ) (i : Fin 3) :
    Fin (d1ActualM k s (actualD1EvenOwner i)) ↪ ActualD1Label k s where
  toFun j := ⟨actualD1EvenOwner i,j⟩
  inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem actualD1SourceLabel_exterior (k s : ℕ) (i : Fin 3) (v : Bool)
    (j : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    actualD1SourceLabelEmbed k s i j ∉ Set.range
      (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,v))) := by
  rw [actualD1Removed_range]
  change ¬(actualD1EvenOwner i = d1ActualPacketTarget (i,v) ∨
    actualD1EvenOwner i +1 = d1ActualPacketTarget (i,v) ∨
    actualD1EvenOwner i +2 = d1ActualPacketTarget (i,v))
  exact (by decide : ∀ (i : Fin 3) (v : Bool),
    ¬(actualD1EvenOwner i = d1ActualPacketTarget (i,v) ∨
      actualD1EvenOwner i +1 = d1ActualPacketTarget (i,v) ∨
      actualD1EvenOwner i +2 = d1ActualPacketTarget (i,v))) i v
end RectangularH3.FirstAxes.SixOne
