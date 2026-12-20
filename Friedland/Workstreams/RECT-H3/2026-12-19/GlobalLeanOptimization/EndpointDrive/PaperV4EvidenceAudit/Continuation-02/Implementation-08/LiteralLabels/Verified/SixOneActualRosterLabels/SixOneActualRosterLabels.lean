import SixOneActualCoreRoster
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
namespace RectangularH3.FirstAxes.SixOne

abbrev ActualD1Label (k s : ℕ) := Sigma (fun g : Fin 6 => Fin (d1ActualM k s g))
abbrev ActualD1Neighbor (k s : ℕ) (d : ActualD1Label k s) := Fin (d1ActualM k s d.1 - 1)

def actualD1OmitEquiv (k s : ℕ) (d : ActualD1Label k s) :
    Option (ActualD1Neighbor k s d) ≃ Fin (d1ActualM k s d.1) :=
  let h : d1ActualM k s d.1 - 1 + 1 = d1ActualM k s d.1 := by have := d.2.isLt; omega
  (finSuccEquiv' ((finCongr h).symm d.2)).symm.trans (finCongr h)

def actualD1Neighbor (k s : ℕ) (d : ActualD1Label k s) (j : ActualD1Neighbor k s d) :
    ActualD1Label k s := ⟨d.1, actualD1OmitEquiv k s d (some j)⟩

theorem actualD1OmitEquiv_none (k s : ℕ) (d : ActualD1Label k s) :
    actualD1OmitEquiv k s d none = d.2 := by
  simp [actualD1OmitEquiv]

theorem actualD1Neighbor_ne (k s : ℕ) (d : ActualD1Label k s) (j : ActualD1Neighbor k s d) :
    actualD1Neighbor k s d j ≠ d := by
  intro h
  have he : actualD1OmitEquiv k s d (some j) = d.2 := by
    rcases d with ⟨i,l⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [← actualD1OmitEquiv_none k s d] at he
  cases (actualD1OmitEquiv k s d).injective he

def actualD1EvenOwner (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩

theorem actualD1EvenOwner_M (k s : ℕ) (i : Fin 3) :
    d1ActualM k s (actualD1EvenOwner i) = 3*k+s-d1EvenK k s i := by
  fin_cases i <;> simp [d1ActualM,d1ActualK,actualD1EvenOwner]

def actualD1Packet {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (d1ActualM k s (actualD1EvenOwner i))) : Bool :=
  let x := (finCongr (actualD1EvenOwner_M k s i)) j
  ((d1ActualPacketPartition k s hk i).symm x).elim (fun _ => true) (fun _ => false)

theorem actualD1Packet_target {k s : ℕ} (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    d1ActualLabelTarget k s hk i ((finCongr (actualD1EvenOwner_M k s i)) j) =
      d1ActualPacketTarget (i,actualD1Packet hk i j) := by
  unfold d1ActualLabelTarget actualD1Packet
  dsimp only
  cases (d1ActualPacketPartition k s hk i).symm
    ((finCongr (actualD1EvenOwner_M k s i)) j) <;> rfl

theorem actualD1Label_card {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) :
    Fintype.card (ActualD1Label k s) = 4*(3*k+s)-1 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hS : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hS with rfl|rfl|rfl <;>
    simp [Fin.sum_univ_six,d1ActualM,d1ActualK,d1EvenK] <;> omega

noncomputable def actualD1CountEquiv {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) :
    Fin (4*(3*k+s)-1) ≃ ActualD1Label k s :=
  (Fintype.equivFinOfCardEq (actualD1Label_card hk hs)).symm
end RectangularH3.FirstAxes.SixOne
