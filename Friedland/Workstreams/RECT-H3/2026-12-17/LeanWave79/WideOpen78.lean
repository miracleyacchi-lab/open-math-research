import WideJoin78
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace RectangularH3.FortyEight.Wide67
open Module MvPolynomial Matrix
noncomputable section
variable {a b n d : ℕ} {I σ : Type} [Fintype I]

/-- A separately witnessed open, with prior data varying in the same
generic argument as the new radial variables. -/
theorem moving_open (A : PairPolys a b I σ) (hcap : d+n ≤ a*b)
    (bound : ∀ z, finrank ℂ (oldSpace A z) ≤ d)
    (witness : ∃ z, finrank ℂ (oldSpace A z) = d) :
    Contact.Generic (fun z : σ ⊕ Marks25 n a b → ℂ =>
      LinearIndependent ℂ ((oldSpace A (z ∘ Sum.inl)).mkQ ∘ Radial25 (z ∘ Sum.inr))) := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨u,hu⟩ := witness
  let S := oldSpace A u
  have hab : finrank ℂ (Pair31 a b) = a*b := by
    rw [finrank_pi_fintype]
    simp [Nat.mul_comm b a]
  have hdim := (Submodule.finrank_quotient_add_finrank S).trans hab
  have hS : finrank ℂ S = d := hu
  obtain ⟨v,hv⟩ := (scalar_open (n:=n) S
    (show n ≤ finrank ℂ (Pair31 a b ⧸ S) by omega)).nonempty
  let w : σ ⊕ Marks25 n a b → ℂ := Sum.elim u v
  have hw : Gale.rankC ((append A n).map (eval w)) = n+d := by
    rw [append_rank]
    change finrank ℂ (S ⊔ Submodule.span ℂ (Set.range (Radial25 v)) : Submodule ℂ (Pair31 a b)) = _
    have h := projected_sum S (Radial25 v)
    rw [finrank_span_eq_card hv,Fintype.card_fin,hS] at h
    exact h.symm
  apply (Gale.generic_rank_ge (append A n) w).mono
  intro z hz
  rw [hw,append_rank] at hz
  let Q := oldSpace A (z ∘ Sum.inl)
  let R := Radial25 (z ∘ Sum.inr)
  have h := projected_sum Q R
  have hQ : finrank ℂ Q ≤ d := bound (z ∘ Sum.inl)
  change n+d ≤ finrank ℂ (Q ⊔ Submodule.span ℂ (Set.range R) : Submodule ℂ (Pair31 a b)) at hz
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Fintype.card_fin]
  change n ≤ finrank ℂ (Submodule.span ℂ (Set.range (Q.mkQ ∘ R)))
  omega


#print axioms moving_open
end
end RectangularH3.FortyEight.Wide67
