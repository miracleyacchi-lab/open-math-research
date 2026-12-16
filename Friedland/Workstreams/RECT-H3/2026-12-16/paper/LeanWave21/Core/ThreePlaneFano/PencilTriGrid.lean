import PencilTriAssembly
import PencilHeteroGlue

namespace RectangularH3.ShortPencil.Tri
open MvPolynomial
noncomputable section

theorem exact_card (d f : ℕ) :
    3*(Fintype.card (Ext3 d f)+7)+7*L (7+3*d) (7+3*f) = 3*((7+3*d)*(7+3*f)) := by
  have hL : L (7+3*d) (7+3*f)=12+3*d+3*f := by unfold L; omega
  rw [hL]
  simp only [Ext3,Strip,Out,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  ring

/-- One common genuine 3-plane pencil per block. Only the fixed seven-head
Fano-plane incidence is checked by reflection; widths and budgets are symbolic. -/
theorem grid_tri {d f n r : ℕ} (hmark : n*7≤r)
    (hcost : 3*((7+3*d)*(7+3*f))≤3*r+7*L (7+3*d) (7+3*f)) :
    GridSpan (7+3*d) (7+3*f) (3*n) r := by
  classical
  let A : Axis3 d ≃ Fin (7+3*d) := Fintype.equivFinOfCardEq (by simp [Axis3,Out,Nat.mul_comm d])
  let B : Axis3 f ≃ Fin (7+3*f) := Fintype.equivFinOfCardEq (by simp [Axis3,Out,Nat.mul_comm f])
  let C : (Σ _ : Fin n, Fin 3) ≃ Fin (3*n) :=
    (Equiv.sigmaEquivProd _ _).trans (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm]))
  obtain ⟨q⟩ : Nonempty ((Σ _ : Fin n, Fin 7) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr (Equiv.sigmaEquivProd (Fin n) (Fin 7))]
    simpa using hmark
  apply Hetero.grid A B C q (fun _ => moment)
  intro g
  have H := exact_card d f
  have hbound : Fintype.card (Ext3 d f) ≤ r-Fintype.card (Fin 7) := by
    simp only [Fintype.card_fin]
    omega
  exact Hetero.slice (Hetero.owner q g) moment Sum.inl Sum.inl
    productX productY hbound all_cells

#print axioms grid_tri
end
end RectangularH3.ShortPencil.Tri
