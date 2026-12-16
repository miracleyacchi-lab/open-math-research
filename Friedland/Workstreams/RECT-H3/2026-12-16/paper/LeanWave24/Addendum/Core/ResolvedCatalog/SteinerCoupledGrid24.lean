import SteinerCoupledCells24
import PencilSteinerExpandedGrid
import MatchingCovers

namespace RectangularH3.ShortPencil.Steiner
noncomputable section

theorem coupled_card {s m : ℕ} (D : Design (3*s+1) m) (d f q : ℕ) (hq : 0<q) :
    3*(Fintype.card (CoupledExt s m d f q)+(3*s+1))+
      (3*s+1)*L (3*s+1+3*d+2) (3*s+1+3*f+q) =
      3*((3*s+1+3*d+2)*(3*s+1+3*f+q))+(q-1) := by
  have h :
      Fintype.card (CoupledExt s m d f q)+1 = Fintype.card (ExpandedExt s m d f 2 q) := by
    simp only [CoupledExt,FlexibleStripe,ExpandedExt,ExpandedStrip,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  have hb := expanded_card D d f 2 q
  rw [←h] at hb
  omega

/-- Two residue rows and one or two residue columns: one exterior
label is saved by filling three previously omitted cells together. -/
theorem grid_coupled {s m d f q n r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (hq : 0<q) (hq' : q≤2) (hmark : n*(3*s+1)≤r)
    (hcost : 3*((3*s+1+3*d+2)*(3*s+1+3*f+q))≤
      3*r+(3*s+1)*L (3*s+1+3*d+2) (3*s+1+3*f+q)) :
    GridSpan (3*s+1+3*d+2) (3*s+1+3*f+q) (3*n) r := by
  classical
  let A : ExpandedAxis s d 2 ≃ Fin (3*s+1+3*d+2) :=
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
  have H := coupled_card D d f q hq
  have hbound : Fintype.card (CoupledExt s m d f q) ≤ r-Fintype.card (Fin (3*s+1)) := by
    simp only [Fintype.card_fin]
    omega
  exact Hetero.slice (Hetero.owner owners g) moment Sum.inl Sum.inl
    (coupledX D hq) (coupledY D hq) hbound (coupled_cells hs D hq)

/-- All exterior residues of any genuine Steiner design now fit the
same inequality, with no extra arithmetic surcharge. -/
theorem grid_all_residues {s m d f p q n r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (hp : p≤2) (hq : q≤2) (hmark : n*(3*s+1)≤r)
    (hcost : 3*((3*s+1+3*d+p)*(3*s+1+3*f+q))≤
      3*r+(3*s+1)*L (3*s+1+3*d+p) (3*s+1+3*f+q)) :
    GridSpan (3*s+1+3*d+p) (3*s+1+3*f+q) (3*n) r := by
  by_cases h : p+q≤2
  · exact grid_expanded_le_two hs D hmark h hcost
  by_cases hp' : p=2
  · subst p; exact grid_coupled hs D (by omega) hq hmark hcost
  have hq' : q=2 := by omega
  subst q
  apply Boundary.Matching.swap_first
  apply grid_coupled (d:=f) (f:=d) hs D (by omega) hp hmark
  have hL (a b : ℕ) : L a b=L b a := by unfold L; rw [Nat.add_comm]
  rwa [Nat.mul_comm (3*s+1+3*f+2),hL (3*s+1+3*f+2)]

#print axioms grid_all_residues
end
end RectangularH3.ShortPencil.Steiner
