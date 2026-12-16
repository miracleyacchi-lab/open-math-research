import Pack31
import FourCyclic30
import FourChain30

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
noncomputable section

abbrev Block (g h : ℕ) := (Fin g × Bool) ⊕ Fin h
abbrev Owner (n g h : ℕ) := Point n ⊕ Block g h × Fin 4
abbrev Row (n g h d : ℕ) := Point n ⊕ (Block g h × Bool) ⊕ Fin d
abbrev Col (n g h f : ℕ) := Owner n g h ⊕ Fin f
abbrev Lab (n g h d f : ℕ) := Space (Row n g h d) (Col n g h f)
abbrev pairs (g h : ℕ) := 2*g+h
abbrev count (n g h : ℕ) := size n + 4*pairs g h

variable {n g h d f : ℕ}

theorem card_block : Fintype.card (Block g h)=pairs g h := by
  simp only [Block,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pairs]
  omega

theorem card_owner : Fintype.card (Owner n g h)=count n g h := by
  simp only [Owner,Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pairs,count]
  omega

def code (u : Owner n g h) : Fin (count n g h) :=
  Fin.cast (show size n+Fintype.card (Block g h × Fin 4)=count n g h by
    rw [Fintype.card_prod,Fintype.card_fin,card_block]; unfold count;omega)
    (finSumFinEquiv (Sum.map id (Fintype.equivFin (Block g h × Fin 4)) u))

theorem code_inj : Function.Injective (code (n:=n) (g:=g) (h:=h)) := by
  intro u v e
  have h0 := finSumFinEquiv.injective (Fin.cast_injective _ e)
  exact (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin (Block g h × Fin 4))).injective h0

def dir (u : Owner n g h) := mark (code u)
theorem dir_old (i : Point n) : dir (g:=g) (h:=h) (.inl i)=mark i := by rfl

def row (p : Block g h) (b : Bool) : Row n g h d := .inr (.inl (p,b))
def col (p : Block g h) (i : Fin 4) : Col n g h f := .inl (.inr (p,i))
def bit (i : Fin 4) : Bool := decide (2 ≤ i.val)
def x : Owner n g h → Row n g h d
  | .inl i => .inl i
  | .inr (p,i) => row p (bit i)
def y : Owner n g h → Col n g h f := Sum.inl

def blockMark (n : ℕ) (p : Block g h) : Fin 4 ↪ Fin (count n g h) where
  toFun i := code (.inr (p,i))
  inj' i j e := by simpa only [Sum.inr.injEq,Prod.mk.injEq,true_and] using code_inj e

structure Owned (S : Lab n g h d f) : Prop where
  left : ∀ i j, cell (x i) j (dir i) ∈ S
  right : ∀ i j, cell i (y j) (dir j) ∈ S
  diag : ∀ i w, cell (x i) (y i) w ∈ S

variable {S : Lab n g h d f}
theorem Owned.oldRow (H : Owned S) (i : Point n) (j : Col n g h f) :
    cell (.inl i) j (mark i) ∈ S := H.left (.inl i) j

theorem Owned.oldCol (H : Owned S) (i : Row n g h d) (j : Point n) :
    cell i (.inl (.inl j)) (mark j) ∈ S := H.right i (.inl j)

theorem Owned.block (H : Owned S) (p : Block g h) (i : Fin 4) (j : Col n g h f) :
    cell (row p (bit i)) j (mark (blockMark n p i)) ∈ S := H.left (.inr (p,i)) j

theorem Owned.four (H : Owned S) (p : Block g h) (j : Col n g h f)
    (prod : ∀ w, cell (row p false) j w + cell (row p true) j w ∈ S) :
    ∀ b w, cell (row p b) j w ∈ S := by
  let u := blockMark n p
  have ne {a b : Fin 4} (e : a≠b) : u a≠u b := u.injective.ne e
  have K := separate S (row p false) (row p true) j j
    (ne (show (0:Fin 4)≠1 by decide)) (ne (show (0:Fin 4)≠2 by decide))
    (ne (show (0:Fin 4)≠3 by decide)) (ne (show (1:Fin 4)≠2 by decide))
    (ne (show (1:Fin 4)≠3 by decide)) (ne (show (2:Fin 4)≠3 by decide))
    (H.block p 0 j) (H.block p 1 j) (H.block p 2 j) (H.block p 3 j) prod
  rintro (_|_)
  · exact K.1
  · exact K.2

#print axioms code_inj
#print axioms Owned.four
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
