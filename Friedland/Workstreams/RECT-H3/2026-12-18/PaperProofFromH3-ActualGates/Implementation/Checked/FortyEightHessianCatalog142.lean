import FortyEightHessianIncidence142
import FortyEightIntegralMeasuredProfile141

/-! Same-conormal geometric inputs and actual integer profile bounds
contradict one checked catalogue row. Both unproved inputs are explicit. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial Set Mixed
noncomputable section
variable {a b c p k n N ρ H a₀ d E q₀ Q : ℕ}

theorem no_actual_hessian_measured_row142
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
    (ha₀ : 0<a₀) (ha₁ : a₀≤a) (hb₀ : 0<b) (hdb : d+1≤b) (hq₀ : 0<q₀)
    (hr : expected a b c+E=a*b) (hql : q₀*b≤E) (hQ : E≤b*Q)
    (row : MixedRow134) (hc : row ∈ allMixedRows134) (hn : row.n=d+1)
    (hπ : row.pi.num*(2*b)+row.pi.den*((d+1)*d)≤2*b*row.pi.den)
    (hMeasured : MeasuredMixedProfile141 row a b (d+1) Q
      (lowChoices132 (d+1) q₀ a₀).card (lowChoices132 d q₀ a₀).card
      H N ρ ((H+ρ)*(a+b-2)))
    (hG : Contact.Generic (fun z : Marks (expected a b c) a b c → ℂ =>
      LinearIndependent ℂ (fun o => radial (xAt z o) (yAt z o)) ∧
      finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H)) :
    ¬ Contact.Generic (fun z => ∀ i,
      n ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i))) := by
  intro hD
  have hF := full_incidence_of_actual_hessian142 h hlong T hT hTc w hw hk hwitness j
    ha hb hd f s hsep t ht out hcover hρ hN hsize hD hG
  exact no_owner_measured_mixed_catalog141 (I := Unit) ha₀ ha₁ hb₀ hdb hq₀ hr hql hQ hc hn hπ
    (fun _ => H) (fun _ => N) (fun _ => ρ) (fun _ => (H+ρ)*(a+b-2))
    (fun _ => out) (fun _ _ _ => hMeasured) (hF.mono (fun _ hf => ⟨(), hf⟩))

#print axioms no_actual_hessian_measured_row142
end
end RectangularH3.FortyEight
