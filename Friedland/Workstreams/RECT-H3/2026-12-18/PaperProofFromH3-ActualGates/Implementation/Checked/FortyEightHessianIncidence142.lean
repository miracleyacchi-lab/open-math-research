import ActualMixedFromHessian142
import FortyEightTruePacketExit140

/-! The actual local Hessian lower bound enters the moving incidence
contradiction at the same marks, with the uniform literal cost. -/
namespace RectangularH3.FortyEight.Mixed
open Module Matrix MvPolynomial Set
noncomputable section
variable {a b c p k n N ρ H : ℕ}

theorem full_incidence_of_actual_hessian142
    (h : Strict a b c) (hlong : L a b < c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (hTc : ∀ z, IsConormal133 z (eval z ∘ T))
    (w : Word133 (expected a b c) a b c) (hw : WordEquivariant133 w)
    (hk : WordInKernel133 w) (hwitness : FirstWitness133 w)
    (j : Fin a) (ha : p+2 ≤ a) (hb : p+2*(k-1) < b) (hd : p+n ≤ b)
    (f : Fin p ↪ Fin (expected a b c)) (s : Fin k ↪ Fin (expected a b c))
    (hsep : ∀ i, s i ∉ Set.range f)
    (t : Fin (p+k) ↪ Fin (expected a b c)) (ht : Set.range t = Set.range f ∪ Set.range s)
    (out : Fin N ↪ Fin (expected a b c)) (hcover : Set.range out = (Set.range t)ᶜ)
    (hρ : 0 < ρ) (hN : ρ ≤ N) (hsize : H+ρ ≤ p*n+k)
    (hD : Contact.Generic (fun z => ∀ i,
      n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i))))
    (hG : Contact.Generic (fun z : Marks (expected a b c) a b c → ℂ =>
      LinearIndependent ℂ (fun o => radial (xAt z o) (yAt z o)) ∧
      finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H)) :
    Contact.Generic (fun z : Fin (expected a b c) × (Fin a ⊕ Fin b) → ℂ =>
      FullIncidence (expected a b c+H) ρ (((H+ρ)*(a+b-2) : ℕ) : ℝ)
        (fun t j i => z (t,.inr j) * z (t,.inl i))
        (fun t i => z (out t,.inl i))) := by
  obtain ⟨l, hl, hp⟩ := actualMixedFromHessian142 h hlong T hT hTc w hw hk hwitness
    ha hb hd hsize f s hsep t ht hD
  exact true_packet_full_incidence_uniform140 T hT j t l hl out hcover hρ hN rfl hp hG

#print axioms full_incidence_of_actual_hessian142
end
end RectangularH3.FortyEight.Mixed
