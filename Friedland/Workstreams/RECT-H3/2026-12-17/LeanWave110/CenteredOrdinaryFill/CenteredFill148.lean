import CenteredVacancies147

/-! Fill all vacancies with actual unreserved exterior labels. The
result bridges directly to the checked common tangent-space proof. -/
namespace RectangularH3.Centered.Bank.SlotMap
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}
variable (V : SlotMap B)

theorem load_credit (k : Fin B.e) :
    V.load k = ∑ p : Label B, credit (V.impact p.1 p.2) k.val := by
  classical
  rw [load,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [V.local_load,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

/-- The preliminary table has no assigned ordinary rows from the
unreserved donors. These are the only sources allowed to fill holes. -/
def EmptyFree : Prop := ∀ j, V.active j = false → ∀ v, V.slot j v = none

variable {V}

theorem ordinary_count (j : Fin B.depth) (h : V.active j = false)
    (v : Fin (C.roster.n (B.idx j.succ))) :
    (V.labelRows j v).length = 1 := by
  simp [labelRows,derivative,h]

namespace Allocation
variable (A : V.Allocation)

theorem credit_add (empty : V.EmptyFree) (p : Label B) (k : Fin B.e) :
    credit (A.completed.impact p.1 p.2) k.val =
      credit (V.impact p.1 p.2) k.val + (if A.seat p = some k then 1 else 0) := by
  rcases p with ⟨j,v⟩
  have he : (A.completed.labelRows j v).length = (V.labelRows j v).length := rfl
  unfold credit impact
  rw [he]
  cases h : V.active j with
  | true =>
    have hslot : A.completed.slot j v = V.slot j v := if_pos h
    rw [hslot,A.no_seat ⟨j,v⟩ h]
    simp
  | false =>
    have hslot : A.completed.slot j v = A.seat ⟨j,v⟩ := if_neg (by simp [h])
    rw [hslot,empty j h v,ordinary_count (V:=V) j h v]
    have hq : (A.seat ⟨j,v⟩).map Fin.val = some k.val ↔ A.seat ⟨j,v⟩ = some k := by
      cases x : A.seat ⟨j,v⟩ with
      | none => simp
      | some z => simp [Fin.ext_iff]
    simp [hq]

theorem fill_exact (empty : V.EmptyFree) (cap : ∀ k, V.load k ≤ B.k) (k : Fin B.e) :
    A.completed.load k = B.k := by
  rw [load_credit]
  simp_rw [A.credit_add empty]
  rw [Finset.sum_add_distrib,← V.load_credit,A.seats_exact]
  have := cap k
  omega

theorem completed_valid (empty : V.EmptyFree) (cap : ∀ k, V.load k ≤ B.k) :
    B.Valid A.completed.instructions :=
  A.completed.valid (A.fill_exact empty cap)

end Allocation

/-- No test of kernel rank remains in these abstract arithmetic
conditions. All labels chosen by the proof already occur in the roster. -/
theorem grid_of_unguarded_partial_books {a b c r : ℕ} {C : Round b r a}
    (B : ∀ g, Bank C g c) (V : ∀ g, SlotMap (B g))
    (empty : ∀ g, (V g).EmptyFree)
    (cap : ∀ g k, (V g).load k ≤ (B g).k)
    (budget : ∀ g, (B g).e * (B g).k ≤ (∑ k, (V g).load k) + Fintype.card (V g).Free) :
    GridSpan a b c r := by
  let A (g : Fin a) := Classical.choice ((V g).allocation (cap g) (budget g))
  exact grid_of_slot_books B (fun g => (A g).completed.instructions)
    (fun g => (A g).completed_valid (empty g) (cap g))

#print axioms Allocation.fill_exact
#print axioms grid_of_unguarded_partial_books
end
end RectangularH3.Centered.Bank.SlotMap
