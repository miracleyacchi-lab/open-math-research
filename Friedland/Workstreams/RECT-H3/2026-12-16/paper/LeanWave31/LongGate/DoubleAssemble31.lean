import DoublePacked31
import DoubleCross31
import DoubleExterior31

namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Double
open MvPolynomial
noncomputable section
variable {n g h d f : ℕ}

abbrev rows (n g h d : ℕ) := size n+2*pairs g h+d
abbrev cols (n g h f : ℕ) := count n g h+f
abbrev outside (n g h d f : ℕ) :=
  Fintype.card (External n d f) + pairs g h*(2*size n) + headCost n g h +
    ((d*pairs g h)*3 + f*pairs g h)

theorem assembled : Pack (outside n g h d f)
    (fun S : Lab n g h d f => Owned S → ∀ i j w, cell i j w ∈ S) := by
  apply ((((old_region.zip full_cross).zip full_double).zip (extra_rows.zip extra_cols))).map
  rintro S ⟨⟨⟨old,cross⟩,duo⟩,⟨er,ec⟩⟩ H
  rintro (i|(⟨p,b⟩|i)) ((j|⟨q,k⟩)|j)
  · exact old H (.inl i) (.inl j)
  · exact cross H q i k
  · exact old H (.inl i) (.inr j)
  · exact duo H p (.inl j) b
  · exact duo H p (.inr (q,k)) b
  · exact ec H j p b
  · exact old H (.inr i) (.inl j)
  · exact er H i q k
  · exact old H (.inr i) (.inr j)

theorem cost (n g h d f : ℕ) :
    4*(outside n g h d f+count n g h)+count n g h*L (rows n g h d) (cols n g h f)+(d+f) =
      4*(rows n g h d*cols n g h f)+4*((d+f+3)/4)+4*pairs g h+2*h := by
  have hL : L (rows n g h d) (cols n g h f)=8*n+12+6*pairs g h+d+f := by
    unfold L rows cols count size;omega
  rw [hL]
  simp only [outside,headCost,load,rows,cols,count,External,Labels,Point,Piece,Packet,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,size,pairs]
  ring

theorem actual_local {a b r : ℕ} (ha : a=rows n g h d) (hb : b=cols n g h f)
    (hcost : 4*(a*b)+4*pairs g h+2*h≤4*r+count n g h*L a b)
    (q : Owner n g h ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (eval p)).mulVec := by
  classical
  let A : Row n g h d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by
      simp only [Row,Block,Point,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
        Fintype.card_bool,ha,rows,pairs]
      omega)
  let B : Col n g h f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by
      unfold Col
      rw [Fintype.card_sum,card_owner,Fintype.card_fin,hb])
  have hc := cost n g h d f
  rw [←ha,←hb] at hc
  have hN : Fintype.card (Fin (outside n g h d f))≤r-Fintype.card (Owner n g h) := by
    rw [Fintype.card_fin,card_owner]
    omega
  obtain ⟨u,v,h⟩ := assembled (n:=n) (g:=g) (h:=h) (d:=d) (f:=f)
  refine Hetero.reindex_local A B q dir <| Hetero.slice q dir x y u v hN ?_
  exact fun S left right diag ordinary => h S ordinary ⟨left,right,diag⟩

#print axioms assembled
#print axioms cost
#print axioms actual_local
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Double
