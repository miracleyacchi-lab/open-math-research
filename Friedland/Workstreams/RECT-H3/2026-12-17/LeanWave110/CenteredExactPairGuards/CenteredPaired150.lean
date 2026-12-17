import CenteredBudget149

/-! Exactly two reserved packets at one receiver, as in CENTERED §1.
All their actual evaluations are embedded into original receiver slots;
all other donors are left unassigned for automatic padding. -/
namespace RectangularH3.Centered.Bank
open Packet
noncomputable section
variable {a b c r : ℕ} {C : Round b r a} {g : Fin a} {B : Bank C g c}

structure PairBook (B : Bank C g c) where
  primary : Fin B.depth
  secondary : Fin B.depth
  distinct : primary ≠ secondary
  first : Fin (C.roster.n (B.idx primary.succ)) ↪ Fin B.e
  second : Fin (C.roster.n (B.idx secondary.succ)) ↪ Fin B.e

namespace PairBook
variable (P : PairBook B)

def active (j : Fin B.depth) : Bool := decide (j = P.primary ∨ j = P.secondary)

def tag (j : Fin B.depth) (v : Fin (C.roster.n (B.idx j.succ))) : Option (Fin B.e) :=
  if h : j = P.primary then
    some (P.first (Fin.cast (congrArg (fun d => C.roster.n (B.idx d.succ)) h) v))
  else if h : j = P.secondary then
    some (P.second (Fin.cast (congrArg (fun d => C.roster.n (B.idx d.succ)) h) v))
  else none

theorem tag_primary (v : Fin (C.roster.n (B.idx P.primary.succ))) :
    P.tag P.primary v = some (P.first v) := by simp [tag]

theorem tag_secondary (v : Fin (C.roster.n (B.idx P.secondary.succ))) :
    P.tag P.secondary v = some (P.second v) := by
  simp [tag,P.distinct.symm]

def map : SlotMap B := by
  refine ⟨P.tag,P.active,?_⟩
  intro j h u v k hu hv
  rcases of_decide_eq_true h with hp | hs
  · subst j
    rw [P.tag_primary] at hu hv
    exact P.first.injective (Option.some.inj (hu.trans hv.symm))
  subst j
  rw [P.tag_secondary] at hu hv
  exact P.second.injective (Option.some.inj (hu.trans hv.symm))

theorem empty : P.map.EmptyFree := by
  intro j h v
  change P.tag j v = none
  have hn : ¬(j = P.primary ∨ j = P.secondary) := of_decide_eq_false h
  have hp : j ≠ P.primary := fun e => hn (.inl e)
  have hs : j ≠ P.secondary := fun e => hn (.inr e)
  simp [tag,hp,hs]

theorem full : P.map.AllReserved := by
  intro j h v
  change ∃ k, P.tag j v = some k
  rcases of_decide_eq_true h with hp | hs
  · subst j
    exact ⟨P.first v,P.tag_primary v⟩
  subst j
  exact ⟨P.second v,P.tag_secondary v⟩

/-- Input permutations order each packet by its tested loads. They can
be selected by an arbitrary sorting algorithm; the scalar inequalities
are checked on the result. The first packet is shifted right (zero-pad
on the left), while the second is reversed to have padding on the right. -/
def opposite (i j : Fin B.depth) (disjoint : i ≠ j)
    (h₁ : C.roster.n (B.idx i.succ) ≤ B.e)
    (h₂ : C.roster.n (B.idx j.succ) ≤ B.e)
    (p : Equiv.Perm (Fin (C.roster.n (B.idx i.succ))))
    (q : Equiv.Perm (Fin (C.roster.n (B.idx j.succ)))) : PairBook B where
  primary := i
  secondary := j
  distinct := disjoint
  first := (p.toEmbedding).trans ⟨fun u => ⟨B.e-C.roster.n (B.idx i.succ)+u.val,
      by have := u.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  second := (q.toEmbedding).trans
    (Fin.revPerm.toEmbedding.trans (Fin.castLEEmb h₂))

/-- Paired packets are governed entirely by per-slot true counts and
the delivered-derivative budget, not by a third-axis filler table. -/
theorem grid_of_paired_books (B : ∀ g, Bank C g c) (P : ∀ g, PairBook (B g))
    (cap : ∀ g k, (P g).map.load k ≤ (B g).k)
    (demand : ∀ g,
      (B g).e * (B g).k - Fintype.card (SlotMap.Label (B g)) ≤ (P g).map.delivered) :
    GridSpan a b c r :=
  SlotMap.grid_of_unguarded_paper_budgets B (fun g => (P g).map)
    (fun g => (P g).empty) (fun g => (P g).full) cap demand

#print axioms opposite
#print axioms grid_of_paired_books
end PairBook
end
end RectangularH3.Centered.Bank
