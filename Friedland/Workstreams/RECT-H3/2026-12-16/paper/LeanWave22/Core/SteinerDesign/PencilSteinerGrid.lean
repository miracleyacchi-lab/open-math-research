import PencilSteinerAssembly
import PencilHeteroGlue

namespace RectangularH3.ShortPencil.Steiner
open MvPolynomial
noncomputable section

theorem exact_card {s m : ℕ} (D : Design (3*s+1) m) (d f : ℕ) :
    3*(Fintype.card (Ext3 s m d f)+(3*s+1))+(3*s+1)*L (3*s+1+3*d) (3*s+1+3*f) =
      3*((3*s+1+3*d)*(3*s+1+3*f)) := by
  have hL : L (3*s+1+3*d) (3*s+1+3*f)=6*s+3*d+3*f := by unfold L; omega
  have hb := D.budget
  rw [show 3*s+1-1=3*s by omega] at hb
  rw [hL]
  calc
    _ = 3*(9*d*f+(6*s+2)*(d+f)+(3*s+1)) + 3*(2*m)+(3*s+1)*(6*s+3*d+3*f) := by
      simp only [Ext3,Strip,Out,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      ring
    _ = _ := by rw [hb]; ring

/-- Any triangular head design gives a full symbolic 3-plane construction.
The head order and both exterior widths may vary. -/
theorem grid_design {s m d f n r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (hmark : n*(3*s+1)≤r)
    (hcost : 3*((3*s+1+3*d)*(3*s+1+3*f))≤3*r+(3*s+1)*L (3*s+1+3*d) (3*s+1+3*f)) :
    GridSpan (3*s+1+3*d) (3*s+1+3*f) (3*n) r := by
  classical
  let A : Axis3 s d ≃ Fin (3*s+1+3*d) :=
    Fintype.equivFinOfCardEq (by simp [Axis3,Out,Nat.mul_comm d])
  let B : Axis3 s f ≃ Fin (3*s+1+3*f) :=
    Fintype.equivFinOfCardEq (by simp [Axis3,Out,Nat.mul_comm f])
  let C : (Σ _ : Fin n, Fin 3) ≃ Fin (3*n) :=
    (Equiv.sigmaEquivProd _ _).trans (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm]))
  obtain ⟨q⟩ : Nonempty ((Σ _ : Fin n, Fin (3*s+1)) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr (Equiv.sigmaEquivProd (Fin n) (Fin (3*s+1)))]
    simpa using hmark
  apply Hetero.grid A B C q (fun _ => moment)
  intro g
  have H := exact_card D d f
  have hbound : Fintype.card (Ext3 s m d f) ≤ r-Fintype.card (Fin (3*s+1)) := by
    simp only [Fintype.card_fin]
    omega
  exact Hetero.slice (Hetero.owner q g) moment Sum.inl Sum.inl
    (productX D) (productY D) hbound (all_cells hs D)

#print axioms grid_design
end
end RectangularH3.ShortPencil.Steiner
