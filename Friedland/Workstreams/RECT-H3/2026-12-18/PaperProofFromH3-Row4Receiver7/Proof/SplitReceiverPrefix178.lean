import SplitR6JointPrefix177
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split178
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split176 RectangularH3.SmallWide.Split177
open RectangularH3.EarlyTransport46

/-- An inclusive prefix of independently checked nonempty receiver opens,
all in the same raw variable space. -/
def ReceiverPrefix (n : ℕ) : Prop :=
  ∀ g : Fin 15, g.val≤n → ReceiverOpen g

theorem extend_receiver_prefix {n : ℕ} (h : ReceiverPrefix n)
    (g : Fin 15) (hg : g.val=n+1) (hop : ReceiverOpen g) :
    ReceiverPrefix (n+1) := by
  intro i hi
  by_cases hn : i.val≤n
  · exact h i hn
  · have he : i=g := Fin.ext (by omega)
    exact he.symm ▸ hop

theorem receivers_prefix6 : ReceiverPrefix 6 := by
  intro g hg
  fin_cases g <;> first
    | exact receiver0_open
    | exact open_receiver1
    | exact open_receiver2
    | exact open_receiver3
    | exact open_receiver4
    | exact open_receiver5
    | exact open_receiver6
    | (exfalso; revert hg; decide +kernel)

theorem ready_of_receiver_prefix {n : ℕ} (h : ReceiverPrefix n) :
    ∃ y : ListOf 593 66, ∃ z : ListOf 593 118,
      ∀ g : Fin 15, g.val≤n → Nonempty (ReceiverReady roster next address y z g) := by
  let S := Finset.univ.filter (fun g : Fin 15 => g.val≤n)
  obtain ⟨y,z,hr⟩ := common_receiver_opens S (fun g hg => h g (Finset.mem_filter.mp hg).2)
  exact ⟨y,z,fun g hg => hr g (Finset.mem_filter.mpr ⟨Finset.mem_univ g,hg⟩)⟩

theorem pilot_grid_of_receiver_prefix (h : ReceiverPrefix 14) : GridSpan 15 66 118 593 :=
  pilot_grid_of_receiver_opens (fun g => h g (Nat.le_of_lt_succ g.isLt))

#print axioms extend_receiver_prefix
#print axioms ready_of_receiver_prefix
#print axioms pilot_grid_of_receiver_prefix
end RectangularH3.SmallWide.Split178
