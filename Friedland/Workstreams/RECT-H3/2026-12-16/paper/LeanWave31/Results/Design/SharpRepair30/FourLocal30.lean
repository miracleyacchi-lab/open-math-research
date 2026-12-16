import FourHead30
import FourStrip30
import FourJoint30
import HeteroReindex26

namespace RectangularH3.ShortPencil.Steiner.Directed.Four
noncomputable section

abbrev Coord (n d : ℕ) := Point n ⊕ Fin d
abbrev External (n d f : ℕ) :=
  (Fin d × Fin f) ⊕ Labels n ⊕ (Fin d × Piece n) ⊕ (Fin f × Piece n) ⊕ Packet d f

variable {n d f : ℕ}

def X : External n d f → Coord n d → ℂ
  | .inl (i,_) => e (.inr i)
  | .inr (.inl l) => headX Sum.inl l
  | .inr (.inr (.inl (i,_))) => e (.inr i)
  | .inr (.inr (.inr (.inl (j,l)))) =>
      two (.inl (src (colColor d j) l)) (.inl (dst (colColor d j) l))
  | .inr (.inr (.inr (.inr g))) => mixX (Sum.inl ∘ base n) Sum.inr g

def Y : External n d f → Coord n f → ℂ
  | .inl (_,j) => e (.inr j)
  | .inr (.inl l) => headY Sum.inl l
  | .inr (.inr (.inl (i,l))) =>
      two (.inl (src (rowColor f i) l)) (.inl (dst (rowColor f i) l))
  | .inr (.inr (.inr (.inl (j,_)))) => e (.inr j)
  | .inr (.inr (.inr (.inr g))) => mixY (Sum.inl ∘ base n) Sum.inr g

theorem together (S : Submodule ℂ (Coord n d × Coord n f × Fin 4 → ℂ))
    (left : ∀ i j, cell (.inl i) j (mark i) ∈ S)
    (right : ∀ i j, cell i (.inl j) (mark j) ∈ S)
    (diag : ∀ i w, cell (.inl i) (.inl i) w ∈ S)
    (prod : ∀ (l : External n d f) w, ten (X l) (Y l) w ∈ S) :
    ∀ i j w, cell i j w ∈ S := by
  have head := full_head S Sum.inl Sum.inl left right diag (fun l => prod (.inr (.inl l)))
  have outer (i j w) : cell (.inr i) (.inr j) w ∈ S := prod (.inl (i,j)) w
  have r (i : Fin d) := strip S (rowColor f i) (fun _ => .inr i) Sum.inl
    (fun _ => right _ _) (by
      intro l w
      convert prod (.inr (.inr (.inl (i,l)))) w using 1
      funext z
      simp only [cell,ten,X,Y,two,Pi.add_apply]
      ring)
  have s (j : Fin f) := strip S (colColor d j) Sum.inl (fun _ => .inr j)
    (fun _ => left _ _) (by
      intro l w
      convert prod (.inr (.inr (.inr (.inl (j,l))))) w using 1
      funext z
      simp only [cell,ten,X,Y,two,Pi.add_apply]
      ring)
  have slots := mixed S (base n) (Sum.inl ∘ base n) (Sum.inl ∘ base n)
    (Sum.inr : Fin d → Coord n d) (Sum.inr : Fin f → Coord n f)
    (fun _ _ => head _ _) outer (fun i => (r i).1) (fun j => (s j).1)
    (fun g => prod (.inr (.inr (.inr (.inr g)))))
  rintro (i|i) (j|j) w
  · exact head i j w
  · exact (s j).2 (slots (.inr j)) i w
  · exact (r i).2 (slots (.inl i)) j w
  · exact outer _ _ w

theorem account (n d f : ℕ) :
    4*(Fintype.card (External n d f)+size n) + size n*L (size n+d) (size n+f) + (d+f) =
      4*((size n+d)*(size n+f)) + 4*((d+f+3)/4) := by
  have hL : L (size n+d) (size n+f)=8*n+12+d+f := by unfold L size; omega
  rw [hL]
  simp only [External,Labels,Point,Piece,Packet,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,size]
  ring

theorem actual_local {n a b r : ℕ} (ha : size n ≤ a) (hb : size n ≤ b)
    (hcost : 4*(a*b) ≤ 4*r+size n*L a b) (q : Point n ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q mark).map (MvPolynomial.eval p)).mulVec := by
  classical
  let d := a-size n
  let f := b-size n
  have hA : size n+d=a := Nat.add_sub_of_le ha
  have hB : size n+f=b := Nat.add_sub_of_le hb
  let A : Coord n d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simpa only [Coord,Point,Fintype.card_sum,Fintype.card_fin] using hA)
  let B : Coord n f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simpa only [Coord,Point,Fintype.card_sum,Fintype.card_fin] using hB)
  have H := account n d f
  rw [hA,hB] at H
  have hbound : Fintype.card (External n d f) ≤ r-Fintype.card (Point n) := by
    simp only [Point,Fintype.card_fin]
    omega
  exact Hetero.reindex_local A B q mark <|
    Hetero.slice q mark Sum.inl Sum.inl X Y hbound together

#print axioms together
#print axioms account
#print axioms actual_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Four
