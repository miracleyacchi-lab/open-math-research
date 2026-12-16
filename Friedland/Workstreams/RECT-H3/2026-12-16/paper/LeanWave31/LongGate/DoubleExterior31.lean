import DoubleChart31
import FourLocal30

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
noncomputable section
variable {n g h d f : ℕ}

def extra (i : Fin d) : Row n g h d := .inr (.inr i)
def oldCol (i : Point n) : Col n g h f := .inl (.inl i)
def ix : Coord n d → Row n g h d := Sum.elim Sum.inl extra
def iy : Coord n f → Col n g h f := Sum.elim oldCol Sum.inr

def X : External n d f → Row n g h d → ℂ
  | .inl (i,_) => e (extra i)
  | .inr (.inl l) => headX Sum.inl l
  | .inr (.inr (.inl (i,_))) => e (extra i)
  | .inr (.inr (.inr (.inl (j,l)))) =>
      two (.inl (src (colColor d j) l)) (.inl (dst (colColor d j) l))
  | .inr (.inr (.inr (.inr a))) => mixX (Sum.inl ∘ base n) extra a

def Y : External n d f → Col n g h f → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl l) => headY oldCol l
  | .inr (.inr (.inl (i,l))) =>
      two (oldCol (src (rowColor f i) l)) (oldCol (dst (rowColor f i) l))
  | .inr (.inr (.inr (.inl (j,_)))) => e (.inr j)
  | .inr (.inr (.inr (.inr a))) => mixY (oldCol ∘ base n) Sum.inr a

theorem old_region : Pack (Fintype.card (External n d f))
    (fun S : Lab n g h d f => Owned S → ∀ i j w, cell (ix i) (iy j) w ∈ S) := by
  refine Pack.ofType (T:=External n d f) rfl X Y ?_
  intro S prod H
  have head := full_head S Sum.inl oldCol H.oldRow H.oldCol
    (fun i => H.diag (.inl i)) (fun l => prod (.inr (.inl l)))
  have outer (i j w) : cell (extra i) (.inr j) w ∈ S := prod (.inl (i,j)) w
  have r (i : Fin d) := strip S (rowColor f i) (fun _ => extra i) oldCol
    (fun _ => H.oldCol _ _) (by
      intro l w
      convert prod (.inr (.inr (.inl (i,l)))) w using 1
      funext z
      simp only [cell,ten,X,Y,two,Pi.add_apply]
      ring)
  have s (j : Fin f) := strip S (colColor d j) Sum.inl (fun _ => .inr j)
    (fun _ => H.oldRow _ _) (by
      intro l w
      convert prod (.inr (.inr (.inr (.inl (j,l))))) w using 1
      funext z
      simp only [cell,ten,X,Y,two,Pi.add_apply]
      ring)
  have slots := mixed S (base n) (Sum.inl ∘ base n) (oldCol ∘ base n)
    (extra : Fin d → Row n g h d) (Sum.inr : Fin f → Col n g h f)
    (fun _ _ => head _ _) outer (fun i => (r i).1) (fun j => (s j).1)
    (fun a => prod (.inr (.inr (.inr (.inr a)))))
  rintro (i|i) (j|j) w
  · exact head i j w
  · exact (s j).2 (slots (.inr j)) i w
  · exact (r i).2 (slots (.inl i)) j w
  · exact outer _ _ w

theorem extra_rows : Pack ((d*pairs g h)*3) (fun S : Lab n g h d f =>
    Owned S → ∀ i p j w, cell (extra i) (col p j) w ∈ S) := by
  let T := Fin d × Block g h × Fin 3
  have hc : Fintype.card T=d*pairs g h*3 := by
    unfold T
    rw [Fintype.card_prod,Fintype.card_prod,card_block,Fintype.card_fin,Fintype.card_fin,Nat.mul_assoc]
  refine Pack.ofType hc (fun k => e (extra k.1))
    (fun k => two (col k.2.1 k.2.2.castSucc) (col k.2.1 k.2.2.succ)) ?_
  intro S prod H i p
  have step (k : Fin 3) (w) : cell (extra i) (col p k.castSucc) w +
      cell (extra i) (col p k.succ) w ∈ S := by
    convert prod (i,p,k) w using 1
    funext z
    simp only [cell,ten,two,Pi.add_apply]
    ring
  exact four_chain S (fun _ => extra i) (col p) (blockMark n p)
    (fun j => H.right _ (.inr (p,j))) (step 0) (step 1) (step 2)

theorem extra_cols : Pack (f*pairs g h) (fun S : Lab n g h d f =>
    Owned S → ∀ j p b w, cell (row p b) (.inr j) w ∈ S) := by
  have hc : Fintype.card (Fin f × Block g h)=f*pairs g h := by
    rw [Fintype.card_prod,card_block,Fintype.card_fin]
  refine Pack.ofType hc (fun k => two (row k.2 false) (row k.2 true)) (fun k => e (.inr k.1)) ?_
  intro S prod H j p
  apply H.four
  intro w
  convert prod (j,p) w using 1
  funext z
  simp only [cell,ten,two,Pi.add_apply]
  ring

#print axioms old_region
#print axioms extra_rows
#print axioms extra_cols
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
