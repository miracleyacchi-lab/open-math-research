import WideInterval37
import SplitGridBridge26

/-! A finite, exact certificate of global feasibility. Owner counts
within each strip need not be guessed, enumerated or all equal.
A lot may pay any discount from zero through a−2. -/
namespace RectangularH3.Wide29.Tickets
open Split26
variable {a b c q p R : ℕ}

structure Lot where
  w : ℕ
  u : ℕ
  count : ℕ

def fee (a : ℕ) (z : Lot) := (a-1)*z.w-z.u

def lo (q p : ℕ) (z : Lot) :=
  if z.u=0 then 0 else q-(p-q)*z.w/z.u

def hi (a q : ℕ) (z : Lot) := min q (fee a z)

def Good (a q p : ℕ) (z : Lot) : Prop :=
  0<z.w ∧ z.u+2≤a ∧ lo q p z≤hi a q z

instance (a q p : ℕ) (z : Lot) : Decidable (Good a q p z) := by
  unfold Good;infer_instance

theorem Good.band {z : Lot} (h : Good a q p z) (ha : 3≤a) (hp : q≤p) :
    Band a q p z.w (fee a z) (lo q p z) (hi a q z) := by
  obtain ⟨hw,hu,hl⟩ := h
  have ht : fee a z+z.u=(a-1)*z.w := Nat.sub_add_cancel
    ((show z.u≤a-1 by omega).trans (Nat.le_mul_of_pos_right _ hw))
  refine single ha hw hu ht hp hl (Nat.min_le_left _ _) (Nat.min_le_right _ _) ?_
  unfold lo
  split
  · rename_i hz
    rw [hz,Nat.zero_mul];omega
  · rename_i hz
    have h₀ : q-(q-(p-q)*z.w/z.u)≤(p-q)*z.w/z.u := by
      generalize (p-q)*z.w/z.u=n
      have := Nat.zero_le n
      omega
    exact (Nat.mul_le_mul_left _ h₀).trans (Nat.mul_div_le _ _)

def bill (l : List Lot) (f : Lot → ℕ) := (l.map fun z => z.count*f z).sum

theorem bands {l : List Lot} (ha : 3≤a) (hp : q≤p)
    (h : l.all (fun z => decide (Good a q p z))=true) :
    Band a q p (bill l Lot.w) (bill l (fee a)) (bill l (lo q p)) (bill l (hi a q)) := by
  induction l with
  | nil => exact Band.zero ..
  | cons z l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa only [bill,List.map_cons,List.sum_cons] using
      ((h.1.band ha hp).times z.count).add (ih h.2)

def Valid (a b q p R : ℕ) (l : List Lot) : Prop :=
  3≤a ∧ q≤p ∧ l.all (fun z => decide (Good a q p z))=true ∧
  bill l Lot.w=b ∧ bill l (fee a)≤R ∧ bill l (lo q p)≤p ∧ p≤bill l (hi a q)

instance (a b q p R : ℕ) (l : List Lot) : Decidable (Valid a b q p R l) := by
  unfold Valid;infer_instance

theorem Valid.piece {l : List Lot} (h : Valid a b q p R l) : Piece a q b R p := by
  obtain ⟨ha,hp,hg,hw,hT,hl,hh⟩ := h
  have G := (bands ha hp hg).finish hl hh hT
  rwa [hw] at G

theorem Valid.grid {l : List Lot} (h : Valid a b c R R l) : GridSpan a b c R :=
  grid_of_realized (realized_bc (h.piece.close le_rfl))

#print axioms Good.band
#print axioms bands
#print axioms Valid.piece
#print axioms Valid.grid
end RectangularH3.Wide29.Tickets
