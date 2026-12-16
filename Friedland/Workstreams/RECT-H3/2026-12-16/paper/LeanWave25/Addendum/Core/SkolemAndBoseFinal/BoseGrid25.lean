import BoseLaw25
import BoseCells25
import SkolemGate25

namespace RectangularH3.ShortPencil.Steiner.Bose
noncomputable section

def law (n : ℕ) : SteinerLaw (Point n) where
  op := op
  idem := op_idem
  comm := op_comm
  inv := op_inv

def finLaw (n : ℕ) : SteinerLaw (Fin (3*(2*n+1))) :=
  (law n).reindex (Fintype.equivFinOfCardEq (by
    simp [Point,Color,Skolem.Layer]
    omega))

theorem design (n : ℕ) : ∃ m, Nonempty (Design (3*(2*n+1)) m) :=
  ⟨_,⟨designOfLaw _ (finLaw n)⟩⟩

theorem ext_card {s m : ℕ} (hs : 0<s) (D : Design (3*s) m) (d f : ℕ) :
    3*(Fintype.card (Ext s m d f)+3*s)+
      3*s*L (3*s+d) (3*s+f) = 3*((3*s+d)*(3*s+f)) := by
  have hL : L (3*s+d) (3*s+f)=2*(3*s-1)+d+f := by unfold L; omega
  rw [hL]
  calc
    _ = 3*(d*f+2*s*(d+f)+3*s)+3*(2*m)+3*s*(2*(3*s-1)+d+f) := by
      simp only [Ext,Strip,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      ring
    _ = 3*(3*s)*(3*s-1+1)+3*(d*f+3*s*(d+f)) := by rw [D.budget]; ring
    _ = _ := by rw [show 3*s-1+1=3*s by omega]; ring

theorem grid {s m d f k r : ℕ} (hs : 0<s) (D : Design (3*s) m)
    (hmark : k*(3*s)≤r)
    (hcost : 3*((3*s+d)*(3*s+f))≤3*r+(3*s)*L (3*s+d) (3*s+f)) :
    GridSpan (3*s+d) (3*s+f) (3*k) r := by
  classical
  let A : Axis s d ≃ Fin (3*s+d) := Fintype.equivFinOfCardEq (by simp [Axis])
  let B : Axis s f ≃ Fin (3*s+f) := Fintype.equivFinOfCardEq (by simp [Axis])
  let C : (Σ _ : Fin k, Fin 3) ≃ Fin (3*k) :=
    (Equiv.sigmaEquivProd _ _).trans (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm]))
  obtain ⟨owners⟩ : Nonempty ((Σ _ : Fin k, Fin (3*s)) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr (Equiv.sigmaEquivProd (Fin k) (Fin (3*s)))]
    simpa using hmark
  apply Hetero.grid A B C owners (fun _ => moment)
  intro g
  have H := ext_card hs D d f
  have hbound : Fintype.card (Ext s m d f) ≤ r-Fintype.card (Fin (3*s)) := by
    rw [Fintype.card_fin]
    omega
  exact Hetero.slice (Hetero.owner owners g) moment Sum.inl Sum.inl
    (extX D) (extY D) hbound (full_cells D)

theorem grid_head {n a b c r : ℕ} (ha : 3*(2*n+1)≤a) (hb : 3*(2*n+1)≤b)
    (hm : catalogSlices c*(3*(2*n+1))≤r)
    (hcost : 3*(a*b)≤3*r+(3*(2*n+1))*L a b) : GridSpan a b c r := by
  obtain ⟨m,⟨D⟩⟩ := design n
  apply grid_of_complex
  apply span_project_last (show c≤3*catalogSlices c by unfold catalogSlices; omega)
  apply complex_of_grid
  have hA := Nat.add_sub_of_le ha
  have hB := Nat.add_sub_of_le hb
  have h := grid (d:=a-3*(2*n+1)) (f:=b-3*(2*n+1)) (by omega) D hm
    (by rwa [hA,hB])
  rwa [hA,hB] at h

#print axioms design
#print axioms grid_head
end
end RectangularH3.ShortPencil.Steiner.Bose
