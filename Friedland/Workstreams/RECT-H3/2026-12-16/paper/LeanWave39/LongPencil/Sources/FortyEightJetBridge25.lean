import FortyEightOutside25
import SpaceSpark
import FortyEightOwnerLimit

/-! Feed the primal TORUS proof directly into the Wave 18 specialization.
    The same polynomial coefficient family is used before and after the
    full-spark open is imposed. All selected objects may depend on the marks. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
variable {a b r N ρ H p w : ℕ}

abbrev Marks25 (r a b : ℕ) := Fin r × (Fin a ⊕ Fin b)
abbrev Radial25 (z : Marks25 r a b → ℂ) (i : Fin r) : Fin b → Fin a → ℂ :=
  fun j k => z (i,Sum.inr j) * z (i,Sum.inl k)

/-- Pointwise data before full spark or a global quotient-rank estimate.
    The p retained lifts can be fewer than H+ρ, as in TORUS §1.1. -/
def JetProfile25 (H p w : ℕ) (out : Fin N ↪ Fin r)
    (C : Matrix (Fin N) (Fin ρ) (MvPolynomial (Marks25 r a b) ℂ))
    (z : Marks25 r a b → ℂ) : Prop :=
  ∃ (S Q : Submodule ℂ (Fin b → Fin a → ℂ))
    (T : Fin p → Submodule ℂ (Fin b → Fin a → ℂ))
    (X : Fin p → Fin b → Fin a → ℂ) (A : Matrix (Fin p) (Fin ρ) ℂ),
    finrank ℂ S = r + H ∧ (∀ t, Radial25 z t ∈ S) ∧
    LinearIndependent ℂ (fun l => Q.mkQ (X l)) ∧ LinearIndependent ℂ A.col ∧
    (∀ e, (∑ i, (C.map (eval z)) i e • Radial25 z (out i)) - (∑ l, A l e • X l) ∈ Q) ∧
    OutsideMotion Q S T X (fun u => Radial25 z (out u)) (fun i k => z (out i,Sum.inl k)) ∧
    ∀ l, finrank ℂ ((T l).map S.mkQ) ≤ w

theorem marked_of_jets25 (out : Fin N ↪ Fin r)
    (C : Matrix (Fin N) (Fin ρ) (MvPolynomial (Marks25 r a b) ℂ))
    (hρ : 0 < ρ) (hp : p ≤ H + ρ)
    (hg : Contact.Generic (fun z => JetProfile25 H p w out C z ∧ RowTransport C z)) :
    MarkedIncidence a b r (fun _ : Unit => H) (fun _ => N) (fun _ => ρ)
      (fun _ => ((H + ρ) * w : ℕ)) (fun _ => out) := by
  obtain ⟨z,⟨_,Q,_,X,A,_,_,hx,ha,rel,_,_⟩,htr⟩ := hg.nonempty
  obtain ⟨s,hs⟩ := nonzero_row_minor _ (relation_rank Q X (fun u => Radial25 z (out u))
    A (C.map (eval z)) rel hx ha)
  have hn : ρ ≤ N := by simpa using Fintype.card_le_of_embedding s
  apply (hg.and (transported_generic_spark C z htr s hs)).mono
  rintro u ⟨⟨⟨S,Q',T,X',A',hd,hrad,_,_,he,hm,hw⟩,_⟩,hspark⟩
  refine ⟨(),hρ,hn,S,C.map (eval u),hd,hrad,hspark,?_⟩
  have hcost : motionCost S T ≤ (H+ρ)*w := by
    unfold motionCost
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i))
    simpa using Nat.mul_le_mul_right w hp
  exact Nat.cast_le.mpr ((moving_incidence_bound Q' S T X' _ _ A' _ he hm).trans hcost)

#print axioms marked_of_jets25
end RectangularH3.FortyEight
