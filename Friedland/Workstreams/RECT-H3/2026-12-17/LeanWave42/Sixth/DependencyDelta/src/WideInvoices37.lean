import WideInvoice37

/-! Arbitrary mixtures of costs, widths and orientations. The pure
arms of two different cuts are never treated as independent points:
they are obtained by the true open-chart split at each join. -/
namespace RectangularH3.Wide29.Tickets
open Split26
variable {a b c q p R : ℕ}

structure Batch where
  q : ℕ
  p : ℕ
  count : ℕ
  strips : List Lot

def Paid (a b R : ℕ) (z : Batch) : Prop :=
  Valid a b z.q z.p R z.strips ∨ Valid b a z.q z.p R z.strips

instance (a b R : ℕ) (z : Batch) : Decidable (Paid a b R z) := by
  unfold Paid;infer_instance

theorem Paid.piece {z : Batch} (h : Paid a b R z) :
    Piece a z.q b R z.p := by
  rcases h with h|h
  · exact h.piece
  · exact realized_ab (realized_bc (realized_ab h.piece))

theorem repeat_piece (F : Piece a q b R p) (n : ℕ) (h : n*p≤R) :
    Piece a (n*q) b R (n*p) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact realized_bc (emptyC ..)
  | succ n ih =>
    rw [Nat.succ_mul] at h
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (ih (by omega)).add F h

def tally (l : List Batch) (f : Batch → ℕ) := (l.map fun z => z.count*f z).sum

theorem collect {l : List Batch}
    (h : l.all (fun z => decide (Paid a b R z))=true)
    (hp : tally l Batch.p≤R) :
    Piece a (tally l Batch.q) b R (tally l Batch.p) := by
  induction l with
  | nil => exact realized_bc (emptyC ..)
  | cons z l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [tally,List.map_cons,List.sum_cons] at hp ⊢
    have G := repeat_piece h.1.piece z.count ((Nat.le_add_right _ _).trans hp)
    exact G.add (ih h.2 ((Nat.le_add_left _ _).trans hp)) hp

theorem grid {l : List Batch}
    (h : l.all (fun z => decide (Paid a b R z))=true)
    (hw : tally l Batch.q=c) (hp : tally l Batch.p≤R) :
    GridSpan a b c R := by
  rw [←hw]
  exact grid_of_realized (realized_bc ((collect h hp).close hp))

#print axioms Paid.piece
#print axioms repeat_piece
#print axioms collect
#print axioms grid
end RectangularH3.Wide29.Tickets
