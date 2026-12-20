import SixOneActualRemovedLabels
namespace RectangularH3.FirstAxes.SixOne
open Function

theorem actualD1Packet_disjoint {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3) :
    Disjoint (Set.range (actualD1A_packet (s:=s) hk i))
      (Set.range (actualD1B_packet (s:=s) hk i)) := by
  rw [Set.disjoint_left]
  rintro l ⟨x,rfl⟩ ⟨y,h⟩
  have he := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have he' := (finCongr (actualD1EvenOwner_M k s i)).symm.injective he
  have hsum := (d1ActualPacketPartition k s hk i).injective he'
  cases hsum

theorem actualD1B_packet_A_exterior {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (d1ActualPB k s i)) :
    actualD1B_packet hk i j ∉ Set.range (actualD1RemovedEmbed k s (d1ActualA i)) := by
  rw [actualD1Removed_range]
  change ¬(actualD1EvenOwner i = d1ActualA i ∨
    actualD1EvenOwner i + 1 = d1ActualA i ∨ actualD1EvenOwner i + 2 = d1ActualA i)
  exact (by decide : ∀ q : Fin 3, ¬(actualD1EvenOwner q = d1ActualA q ∨
    actualD1EvenOwner q + 1 = d1ActualA q ∨ actualD1EvenOwner q + 2 = d1ActualA q)) i

theorem actualD1A_packet_B_exterior {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (d1ActualPA k s i)) :
    actualD1A_packet hk i j ∉ Set.range (actualD1RemovedEmbed k s (d1ActualB i)) := by
  rw [actualD1Removed_range]
  change ¬(actualD1EvenOwner i = d1ActualB i ∨
    actualD1EvenOwner i + 1 = d1ActualB i ∨ actualD1EvenOwner i + 2 = d1ActualB i)
  exact (by decide : ∀ q : Fin 3, ¬(actualD1EvenOwner q = d1ActualB q ∨
    actualD1EvenOwner q + 1 = d1ActualB q ∨ actualD1EvenOwner q + 2 = d1ActualB q)) i
end RectangularH3.FirstAxes.SixOne
