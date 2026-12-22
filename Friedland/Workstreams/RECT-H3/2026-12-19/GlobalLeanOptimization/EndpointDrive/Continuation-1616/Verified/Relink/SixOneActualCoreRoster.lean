import SixOneD1OddRoster
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.SplitIfs
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.FirstAxes.SixOne

def d1ActualA (i : Fin 3) : Fin 6 := ⟨(2*i.val+3)%6, Nat.mod_lt _ (by decide)⟩
def d1ActualB (i : Fin 3) : Fin 6 := ⟨(2*i.val+4)%6, Nat.mod_lt _ (by decide)⟩

def d1ActualPacketTarget (p : Fin 3 × Bool) : Fin 6 :=
  if p.2 then d1ActualA p.1 else d1ActualB p.1

theorem d1ActualPacketTarget_injective : Function.Injective d1ActualPacketTarget := by
  decide

def d1ActualPB (k s : ℕ) (i : Fin 3) : ℕ :=
  if s=0 ∧ d1EvenK k s (i+2)=k then 2
  else if s=2 ∧ d1EvenK k s (i+2)=k+1 then 3 else 0

def d1ActualPA (k s : ℕ) (i : Fin 3) : ℕ := 3*k+s-d1EvenK k s i-d1ActualPB k s i

theorem d1ActualSplit_counts (k s : ℕ) (hk : 9 ≤ k) (i : Fin 3) :
    d1ActualPA k s i + d1ActualPB k s i = 3*k+s-d1EvenK k s i := by
  have hK : d1EvenK k s i ≤ k+1 := by unfold d1EvenK; split_ifs <;> omega
  have hB : d1ActualPB k s i ≤ 3 := by unfold d1ActualPB; split_ifs <;> omega
  unfold d1ActualPA
  omega

def d1ActualPacketPartition (k s : ℕ) (hk : 9 ≤ k) (i : Fin 3) :
    Fin (d1ActualPA k s i) ⊕ Fin (d1ActualPB k s i) ≃ Fin (3*k+s-d1EvenK k s i) :=
  finSumFinEquiv.trans (finCongr (d1ActualSplit_counts k s hk i))

def d1ActualLabelTarget (k s : ℕ) (hk : 9 ≤ k) (i : Fin 3)
    (j : Fin (3*k+s-d1EvenK k s i)) : Fin 6 :=
  ((d1ActualPacketPartition k s hk i).symm j).elim
    (fun _ => d1ActualA i) (fun _ => d1ActualB i)

theorem d1ActualLabel_unique_source (k s : ℕ) (hk : 9 ≤ k)
    (i i' : Fin 3) (j : Fin (3*k+s-d1EvenK k s i))
    (j' : Fin (3*k+s-d1EvenK k s i'))
    (h : d1ActualLabelTarget k s hk i j = d1ActualLabelTarget k s hk i' j') :
    i=i' := by
  unfold d1ActualLabelTarget at h
  rcases e : (d1ActualPacketPartition k s hk i).symm j with a|a <;>
  rcases e' : (d1ActualPacketPartition k s hk i').symm j' with b|b <;>
    simp only [e,e',Sum.elim_inl,Sum.elim_inr] at h
  · exact congrArg Prod.fst (d1ActualPacketTarget_injective (show
      d1ActualPacketTarget (i,true) = d1ActualPacketTarget (i',true) from h))
  · exact congrArg Prod.fst (d1ActualPacketTarget_injective (show
      d1ActualPacketTarget (i,true) = d1ActualPacketTarget (i',false) from h))
  · exact congrArg Prod.fst (d1ActualPacketTarget_injective (show
      d1ActualPacketTarget (i,false) = d1ActualPacketTarget (i',true) from h))
  · exact congrArg Prod.fst (d1ActualPacketTarget_injective (show
      d1ActualPacketTarget (i,false) = d1ActualPacketTarget (i',false) from h))

theorem d1ActualEvenBudget {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) :
    let K := d1EvenK k s (i+2)
    let p := d1ActualPB k s i
    let b := 3*k+s
    p ≤ 2*b-1 ∧ K*(U-1) ≤ (2*b-1)+p ∧ (p=0 ∨ p=2 ∨ p=3) := by
  have hkm : k-1 ≠ k := by omega
  have hS : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hS with rfl|rfl|rfl <;> rcases hU with rfl|rfl <;> fin_cases i <;>
    simp [d1EvenK,d1ActualPB,hkm] <;> omega

def d1ActualK (k s : ℕ) (i : Fin 6) : ℕ :=
  if i=0 then d1EvenK k s 0 else if i=1 then d1EvenK k s 2+1 else if i=2 then d1EvenK k s 1
  else if i=3 then d1EvenK k s 0+1 else if i=4 then d1EvenK k s 2 else d1EvenK k s 1+1

def d1ActualM (k s : ℕ) (g : Fin 6) : ℕ := 3*k+s-d1ActualK k s g

theorem d1ActualFullDimensions {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (i : Fin 6) :
    d1ActualM k s i =
      (d1ActualK k s (i+1)-1) + (d1ActualK k s (i+2)-1) +
        (if i.val%2=0 then 2 else 1) := by
  have hS : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hS with rfl|rfl|rfl <;> fin_cases i <;>
    simp [d1ActualM,d1ActualK,d1EvenK] <;> omega

theorem d1ActualRemovedCapacity {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (i : Fin 6) :
    d1ActualM k s i + d1ActualM k s (i+5) + d1ActualM k s (i+4) =
      2*(3*k+s)-1+(if i.val%2=0 then 1 else 0) := by
  have hS : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hS with rfl|rfl|rfl <;> fin_cases i <;>
    simp [d1ActualM,d1ActualK,d1EvenK] <;> omega

end RectangularH3.FirstAxes.SixOne
