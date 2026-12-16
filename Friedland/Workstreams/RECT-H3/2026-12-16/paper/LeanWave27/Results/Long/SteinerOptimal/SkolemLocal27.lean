import SkolemGate25
import HeteroFlip26

namespace RectangularH3.ShortPencil.Steiner
open MvPolynomial
noncomputable section

theorem local_from_design_forward {s m a b r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (ha : 3*s+1≤a) (hb : 3*s+1≤b)
    (hcost : 3*(a*b)≤3*r+(3*s+1)*L a b)
    (horder : (a-(3*s+1))%3+(b-(3*s+1))%3≤2 ∨ (a-(3*s+1))%3=2)
    (q : Fin (3*s+1) ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (eval p)).mulVec := by
  classical
  let d := (a-(3*s+1))/3
  let f := (b-(3*s+1))/3
  let i := (a-(3*s+1))%3
  let j := (b-(3*s+1))%3
  have hA : 3*s+1+3*d+i=a := by dsimp [d,i]; omega
  have hB : 3*s+1+3*f+j=b := by dsimp [f,j]; omega
  let A : ExpandedAxis s d i ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simpa [ExpandedAxis,Outside,Out,Nat.mul_comm d,Nat.add_assoc] using hA)
  let B : ExpandedAxis s f j ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simpa [ExpandedAxis,Outside,Out,Nat.mul_comm f,Nat.add_assoc] using hB)
  by_cases hsmall : i+j≤2
  · have H := expanded_card D d f i j
    rw [hA,hB] at H
    have hbound : Fintype.card (ExpandedExt s m d f i j)≤r-Fintype.card (Fin (3*s+1)) := by
      rw [Fintype.card_fin]
      omega
    apply Hetero.reindex_local A B q moment
    exact Hetero.slice q moment Sum.inl Sum.inl (expandedProductX D) (expandedProductY D)
      hbound (expanded_cells hs D)
  · have hi : i=2 := by
      change i+j≤2 ∨ i=2 at horder
      omega
    have hj : 0<j := by omega
    have H := coupled_card D d f j hj
    have hA2 : 3*s+1+3*d+2=a := by omega
    rw [hA2,hB] at H
    have hbound : Fintype.card (CoupledExt s m d f j)≤r-Fintype.card (Fin (3*s+1)) := by
      rw [Fintype.card_fin]
      have hj' : j≤2 := by dsimp [j]; omega
      omega
    let A2 : ExpandedAxis s d 2 ≃ Fin a :=
      Fintype.equivFinOfCardEq (by simpa [ExpandedAxis,Outside,Out,Nat.mul_comm d,Nat.add_assoc] using hA2)
    apply Hetero.reindex_local A2 B q moment
    exact Hetero.slice q moment Sum.inl Sum.inl (coupledX D hj) (coupledY D hj)
      hbound (coupled_cells hs D hj)

theorem local_from_design {s m a b r : ℕ} (hs : 0<s) (D : Design (3*s+1) m)
    (ha : 3*s+1≤a) (hb : 3*s+1≤b)
    (hcost : 3*(a*b)≤3*r+(3*s+1)*L a b)
    (q : Fin (3*s+1) ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (eval p)).mulVec := by
  by_cases h : (a-(3*s+1))%3+(b-(3*s+1))%3≤2 ∨ (a-(3*s+1))%3=2
  · exact local_from_design_forward hs D ha hb hcost h q
  · apply Hetero.flip_local q moment
    apply local_from_design_forward hs D hb ha _ _ q
    · simpa only [Nat.mul_comm b a,show L b a=L a b by unfold L; rw [Nat.add_comm b a]]
        using hcost
    · omega

theorem skolem_local {n a b r : ℕ} (hn : 0<n) (ha : 3*(2*n)+1≤a) (hb : 3*(2*n)+1≤b)
    (hcost : 3*(a*b)≤3*r+(3*(2*n)+1)*L a b) (q : Fin (3*(2*n)+1) ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (eval p)).mulVec := by
  obtain ⟨m,⟨D⟩⟩ := Skolem.design hn
  exact local_from_design (by omega) D ha hb hcost q

#print axioms skolem_local
end
end RectangularH3.ShortPencil.Steiner
