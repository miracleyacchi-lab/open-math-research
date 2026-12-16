import FoldHead34
import FoldReserve34
namespace RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
noncomputable section
open Double MvPolynomial
variable {n g h f m k : ℕ}

abbrev rowsF (n g h : ℕ) := 3*n+5+2*pairs g h
abbrev out (n g h f k m : ℕ) := headCost n g h+f*pairs g h+k+(f*(m+1)+(f+3)/4)
abbrev total (n g h f k m : ℕ) := out n g h f k m + count n g h

theorem all_products (A : Pack k (fun S : T n g h f => Core S))
    (B : ReserveAll n g h f m) :
    Pack (out n g h f k m)
      (fun S : T n g h f => Active S → ∀ i j w, cell i j w ∈ S) := by
  apply (((standard (n:=n) (g:=g) (h:=h) (f:=f)).zip A).zip (cluster_all B)).map
  rintro S ⟨⟨r,p⟩,q⟩ H (i|i|⟨t,b⟩) (j|j)
  · exact (p H).1 i j
  · exact (q H j).1 i
  · exact (p H).2 i j
  · exact (q H j).2 i
  · exact r H t b _
  · exact r H t b _

theorem realize {a b r : ℕ} (A : Pack k (fun S : T n g h f => Core S))
    (B : ReserveAll n g h f m) (ha : a=rowsF n g h) (hb : b=Double.cols n g h f)
    (hr : total n g h f k m≤r) (q : Owner n g h ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q dir).map (eval p)).mulVec := by
  classical
  let F : R n g h ≃ Fin a := Fintype.equivFinOfCardEq (by
    simp only [R,Fold.A,Fold.B,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      ha,rowsF,pairs]
    omega)
  let G : Double.Col n g h f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by unfold Double.Col;rw [Fintype.card_sum,card_owner,Fintype.card_fin,hb])
  have hN : Fintype.card (Fin (out n g h f k m))≤r-Fintype.card (Owner n g h) := by
    rw [Fintype.card_fin,card_owner]
    unfold total at hr
    omega
  obtain ⟨X,Y,P⟩ := all_products A B
  let α : Owner n g h → R n g h := fun u => fold (x (d:=0) u)
  refine Hetero.reindex_local F G q dir <| Hetero.slice q dir α y X Y hN ?_
  intro S l r d e
  apply P S e
  unfold Active
  constructor
  · intro i j;rw [Submodule.mem_comap,proj_cell];exact l i j
  · intro i j;rw [Submodule.mem_comap,proj_cell];exact r (fold i) j
  intro i w;rw [Submodule.mem_comap,proj_cell];exact d i w

#print axioms all_products
#print axioms realize
end
end RectangularH3.ShortPencil.Steiner.Directed.Four.Fold
