import SixOneActualD1SourceOnlyRawMatrix
import SixOneActualPacketSlope
import SixOneActualReceiverBudget
namespace RectangularH3.FirstAxes.SixOne
open Function
noncomputable section

def actualD1PhysicalPacketPartitionA {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3) :
    Fin (d1ActualPA k s i) ⊕ Fin (d1ActualPB k s i) ≃
      Fin (d1ActualM k s (actualD1EvenOwner i)) :=
  (d1ActualPacketPartition k s hk i).trans (finCongr (actualD1EvenOwner_M k s i).symm)

def actualD1PhysicalPacketPartitionB {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3) :
    Fin (d1ActualPB k s i) ⊕ Fin (d1ActualPA k s i) ≃
      Fin (d1ActualM k s (actualD1EvenOwner i)) :=
  (Equiv.sumComm _ _).trans (actualD1PhysicalPacketPartitionA hk i)

def actualSourceRate {L P N : Type*} (selected : L → Bool)
    (owner : P → L) (nb : P → N → L) (nodes speeds : L → ℂ) (d : P) (j : N) : ℂ :=
  if selected (nb d j) then
    (speeds (nb d j) - speeds (owner d)) / (nodes (nb d j) - nodes (owner d)) else 0

theorem actualSourceRate_off {L P N F : Type*}
    (partition : P ⊕ F ≃ L) (nb : P → N → L) (nodes speeds : L → ℂ)
    (d : P) (j : N) (h : nb d j ∉ Set.range (fun p => partition (Sum.inl p))) :
    actualSourceRate (fun l => (partition.symm l).elim (fun _ => true) (fun _ => false))
      (fun p => partition (Sum.inl p)) nb nodes speeds d j = 0 := by
  have he := partition.apply_symm_apply (nb d j)
  unfold actualSourceRate
  cases h' : partition.symm (nb d j) with
  | inl p =>
    rw [h'] at he
    exact False.elim (h ⟨p,he⟩)
  | inr l => simp [h']
end
end RectangularH3.FirstAxes.SixOne
