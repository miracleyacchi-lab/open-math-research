import PencilSteinerExpandedAssembly
import PencilSteinerFamily

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

theorem expanded_card {s m : ℕ} (D : Design (3*s+1) m) (d f p q : ℕ) :
    3*(Fintype.card (ExpandedExt s m d f p q)+(3*s+1))+
      (3*s+1)*L (3*s+1+3*d+p) (3*s+1+3*f+q) =
      3*((3*s+1+3*d+p)*(3*s+1+3*f+q))+(p+q) := by
  have hL : L (3*s+1+3*d+p) (3*s+1+3*f+q)=6*s+(3*d+p)+(3*f+q) := by
    unfold L
    omega
  have hb := D.budget
  rw [show 3*s+1-1=3*s by omega] at hb
  rw [hL]
  calc
    _ = 3*((3*d+p)*(3*f+q)+2*s*((3*d+p)+(3*f+q))+2*(d+f)+p+q+(3*s+1))
        +3*(2*m)+(3*s+1)*(6*s+(3*d+p)+(3*f+q)) := by
      simp only [ExpandedExt,ExpandedStrip,Outside,Out,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_fin]
      ring
    _ = _ := by rw [hb]; ring

/-- Keep genuinely unpaired exterior residues, rather than padding both
matrix axes. The only extra integer requirement is the sum of the residues. -/
theorem grid_expanded {s m d f p q n r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (hmark : n*(3*s+1)≤r)
    (hcost : 3*((3*s+1+3*d+p)*(3*s+1+3*f+q))+(p+q)≤
      3*r+(3*s+1)*L (3*s+1+3*d+p) (3*s+1+3*f+q)) :
    GridSpan (3*s+1+3*d+p) (3*s+1+3*f+q) (3*n) r := by
  classical
  let A : ExpandedAxis s d p ≃ Fin (3*s+1+3*d+p) :=
    Fintype.equivFinOfCardEq (by simp [ExpandedAxis,Outside,Out,Nat.mul_comm d,Nat.add_assoc])
  let B : ExpandedAxis s f q ≃ Fin (3*s+1+3*f+q) :=
    Fintype.equivFinOfCardEq (by simp [ExpandedAxis,Outside,Out,Nat.mul_comm f,Nat.add_assoc])
  let C : (Σ _ : Fin n, Fin 3) ≃ Fin (3*n) :=
    (Equiv.sigmaEquivProd _ _).trans (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm]))
  obtain ⟨owners⟩ : Nonempty ((Σ _ : Fin n, Fin (3*s+1)) ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr (Equiv.sigmaEquivProd (Fin n) (Fin (3*s+1)))]
    simpa using hmark
  apply Hetero.grid A B C owners (fun _ => moment)
  intro g
  have H := expanded_card D d f p q
  have hbound : Fintype.card (ExpandedExt s m d f p q) ≤ r-Fintype.card (Fin (3*s+1)) := by
    simp only [Fintype.card_fin]
    omega
  exact Hetero.slice (Hetero.owner owners g) moment Sum.inl Sum.inl
    (expandedProductX D) (expandedProductY D) hbound (expanded_cells hs D)

/-- A residue total of at most two fits automatically at the original
sufficient ceiling budget, with no extra labels. -/
theorem grid_expanded_le_two {s m d f p q n r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (hmark : n*(3*s+1)≤r) (hres : p+q≤2)
    (hcost : 3*((3*s+1+3*d+p)*(3*s+1+3*f+q))≤
      3*r+(3*s+1)*L (3*s+1+3*d+p) (3*s+1+3*f+q)) :
    GridSpan (3*s+1+3*d+p) (3*s+1+3*f+q) (3*n) r := by
  have H := expanded_card D d f p q
  exact grid_expanded hs D hmark (by omega)

#print axioms grid_expanded
#print axioms grid_expanded_le_two
end
end RectangularH3.ShortPencil.Steiner
