import CenteredFill148

/-! Reusable exact accounting for the CENTERED paper's inequality
D ≥ K e − N. Ordinary rows are counted once even after several
derivatives choose the same evaluation. -/
namespace RectangularH3.Centered.Bank.SlotMap
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}
variable (V : SlotMap B)

abbrev Reserved := {p : Label B // V.active p.1 = true}

/-- Every reserved evaluation is used once, including one that sends no
derivatives to the receiver. The slot map is a function on original labels. -/
def AllReserved : Prop :=
  ∀ j, V.active j = true → ∀ v, ∃ k, V.slot j v = some k

def delivered := ∑ p : Label B, (V.derivative p.1 p.2).length

theorem credit_total (empty : V.EmptyFree) (reserved : V.AllReserved) (p : Label B) :
    (∑ k : Fin B.e, credit (V.impact p.1 p.2) k.val) =
      (if V.active p.1 then 1 else 0) + (V.derivative p.1 p.2).length := by
  classical
  rcases p with ⟨j,v⟩
  cases h : V.active j with
  | false =>
    have eq : V.slot j v = none := empty j h v
    simp [impact,credit,eq,h,derivative]
  | true =>
    obtain ⟨k,hk⟩ := reserved j h v
    have eq (x : Fin B.e) :
        credit (V.impact j v) x.val =
          if k = x then (V.labelRows j v).length else 0 := by
      simp [impact,credit,hk,Fin.ext_iff]
    simp_rw [eq]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [labelRows,Nat.add_comm]

theorem reservation_count :
    (∑ p : Label B, if V.active p.1 then (1 : ℕ) else 0) = Fintype.card V.Reserved := by
  classical
  rw [←Finset.sum_filter,Fintype.card_subtype]
  simp

theorem free_reserved :
    Fintype.card V.Reserved + Fintype.card V.Free = Fintype.card (Label B) := by
  classical
  have he : Fintype.card V.Free = Fintype.card {p : Label B // ¬ V.active p.1 = true} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun p => by cases V.active p.1 <;> simp))
  rw [he,Fintype.card_subtype_compl]
  change Fintype.card {p : Label B // V.active p.1 = true} +
    (Fintype.card (Label B) - Fintype.card {p : Label B // V.active p.1 = true}) = _
  have hle := Fintype.card_subtype_le (fun p : Label B => V.active p.1 = true)
  omega

theorem total_load (empty : V.EmptyFree) (reserved : V.AllReserved) :
    (∑ k, V.load k) = Fintype.card V.Reserved + V.delivered := by
  simp_rw [V.load_credit]
  rw [Finset.sum_comm]
  simp_rw [V.credit_total empty reserved]
  rw [Finset.sum_add_distrib,V.reservation_count]
  rfl

theorem budget_iff (empty : V.EmptyFree) (reserved : V.AllReserved) :
    (B.e*B.k ≤ (∑ k, V.load k) + Fintype.card V.Free) ↔
      B.e*B.k - Fintype.card (Label B) ≤ V.delivered := by
  rw [V.total_load empty reserved]
  have h := V.free_reserved
  omega

/-- This consumes exactly the unguarded paper test, with N equal to
the number of physical exterior labels in the given receiver's bank.
A complete padding table is neither supplied nor checked. -/
theorem grid_of_unguarded_paper_budgets {a b c r : ℕ} {C : Round b r a}
    (B : ∀ g, Bank C g c) (V : ∀ g, SlotMap (B g))
    (empty : ∀ g, (V g).EmptyFree) (reserved : ∀ g, (V g).AllReserved)
    (cap : ∀ g k, (V g).load k ≤ (B g).k)
    (demand : ∀ g, (B g).e * (B g).k - Fintype.card (Label (B g)) ≤ (V g).delivered) :
    GridSpan a b c r :=
  grid_of_unguarded_partial_books B V empty cap
    (fun g => ((V g).budget_iff (empty g) (reserved g)).mpr (demand g))

#print axioms budget_iff
#print axioms grid_of_unguarded_paper_budgets
end
end RectangularH3.Centered.Bank.SlotMap
