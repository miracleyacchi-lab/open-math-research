import BoseGrid25
import HeteroReindex26

namespace RectangularH3.ShortPencil.Steiner.Bose
open MvPolynomial
noncomputable section

/-- Local three-plane Bose witness in common matrix axes, with its own
chosen set of labels and no constraint from the number of other planes. -/
theorem bose_local {n a b r : ℕ} (ha : 3*(2*n+1)≤a) (hb : 3*(2*n+1)≤b)
    (hcost : 3*(a*b)≤3*r+3*(2*n+1)*L a b)
    (q : Fin (3*(2*n+1)) ↪ Fin r) :
    ∃ p : Hetero.Var (Fin a) (Fin b) r → ℂ,
      Function.Surjective ((Hetero.matrix q moment).map (eval p)).mulVec := by
  classical
  obtain ⟨m,⟨D⟩⟩ := design n
  let d := a-3*(2*n+1)
  let f := b-3*(2*n+1)
  have hA : 3*(2*n+1)+d=a := Nat.add_sub_of_le ha
  have hB : 3*(2*n+1)+f=b := Nat.add_sub_of_le hb
  let A : Axis (2*n+1) d ≃ Fin a :=
    Fintype.equivFinOfCardEq (by simpa only [Axis,Fintype.card_sum,Fintype.card_fin] using hA)
  let B : Axis (2*n+1) f ≃ Fin b :=
    Fintype.equivFinOfCardEq (by simpa only [Axis,Fintype.card_sum,Fintype.card_fin] using hB)
  have hbound : Fintype.card (Ext (2*n+1) m d f)≤r-Fintype.card (Fin (3*(2*n+1))) := by
    have H := ext_card (by omega) D d f
    rw [hA,hB] at H
    rw [Fintype.card_fin]
    omega
  exact Hetero.reindex_local A B q moment <|
    Hetero.slice q moment Sum.inl Sum.inl (extX D) (extY D) hbound (full_cells D)

#print axioms bose_local
end
end RectangularH3.ShortPencil.Steiner.Bose
