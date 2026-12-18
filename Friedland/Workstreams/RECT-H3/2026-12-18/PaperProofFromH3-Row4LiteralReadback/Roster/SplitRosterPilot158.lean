import SplitRoster158
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split153
open scoped BigOperators
noncomputable section

def m (i : Fin 15) : ℕ := (#[39,40,39,40,39,40,39,40,39,40,39,40,39,40,40] : Array ℕ)[i.val]!
def p (i : Fin 15) : ℕ := (#[0,39,79,118,158,197,237,276,316,355,395,434,474,513,553] : Array ℕ)[i.val]!
def core (i : Fin 15) : ℕ := (#[26,14,26,14,26,14,26,14,26,14,26,14,14,15,14] : Array ℕ)[i.val]!
def tails (i : Fin 15) : ℕ := (#[13,12,13,12,13,12,13,12,13,12,13,12,11,10,12] : Array ℕ)[i.val]!
def mask (i : Fin 15) : ℕ := (#[408021897216,49291136,270582939648,48242560,541165879296,48242432,257698037760,54533888,103079215104,58727936,0,41950208,14688000,31465216,57679808] : Array ℕ)[i.val]!

theorem segment_end (i : Fin 15) : p i+m i≤593 := by
  fin_cases i <;> decide +kernel

theorem segment_disjoint (i j : Fin 15) (h : i<j) : p i+m i≤p j := by
  suffices H : ∀ j : Fin 15, i<j → p i+m i≤p j from H j h
  fin_cases i <;> decide +kernel

theorem total_mass : (∑ i,m i)=593 := by decide +kernel

def roster : (Σ i,Fin (m i)) ≃ Fin 593 :=
  intervalRoster m p segment_end segment_disjoint total_mass

def paint (i : Fin 15) (l : Fin (m i)) : Fin 15 :=
  let right := if l.val<core i+tails i ∧ (mask i).testBit l.val then 1 else 0
  ⟨(i.val+2+right)%15,Nat.mod_lt _ (by decide)⟩

def address : SplitAddress 15 593 := withSplitAddress roster core tails paint

@[simp] theorem roster_number (i : Fin 15) (l : Fin (m i)) :
    (roster ⟨i,l⟩).val=p i+l.val := rfl

@[simp] theorem label_order (i : Fin 15) (l : Fin (m i)) :
    address.order (roster ⟨i,l⟩)=p i+l.val := rfl

theorem exact_axis : (15*66*118+15+66+118-3)/(15+66+118-2)=593 := by decide

#print axioms address
#print axioms label_order
end
end RectangularH3.SmallWide.Split158.Pilot
