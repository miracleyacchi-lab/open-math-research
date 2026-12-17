import ActualJointContactDimension145
import FortyEightTruePacketExit140

namespace RectangularH3.FortyEight.Mixed
open Module Matrix MvPolynomial Set
noncomputable section
variable {a b c p k m H N ρ : ℕ}

/-- The pure exit allows p=a; no two unused first-axis marks are needed. -/
theorem actualPureIncidence145 (h : Strict a b c) (hlong : L a b < c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (f : Fin p ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (hcover : Set.range out = (Set.range f)ᶜ)
    (ha : p ≤ a) (hd : p+m ≤ b) (hρ : 0 < ρ) (hN : ρ ≤ N)
    (hsize : H+ρ ≤ p*m)
    (hD : Contact.Generic (fun z => ∀ i, m ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i))))
    (hH : Contact.Generic (fun z => finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H)) :
    Contact.Generic (fun z : Fin (expected a b c) × (Fin a ⊕ Fin b) → ℂ =>
      FullIncidence (expected a b c+H) ρ (((H+ρ)*(a+b-2) : ℕ) : ℝ)
        (fun t j i => z (t,.inr j) * z (t,.inl i)) (fun t i => z (out t,.inl i))) := by
  obtain ⟨e⟩ : Nonempty (Fin (H+ρ) ↪ (Fin p × Fin m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  have hc := actualFullOwnerStrict142 h T hT f ha (strict_long_second_axis_room133 h hlong) hd hD
  have hR := actual_radial_open132 (c := c) (strict_radial_room132 h)
  have hpa := h.first
  refine true_packet_full_incidence_uniform140 T hT ⟨0,by omega⟩ f
    (fun u => f (e u).1) (fun u => Set.mem_range_self _) out hcover hρ hN rfl ?_ (hR.and hH)
  apply hc.mono
  rintro z ⟨v,hv,hli⟩
  exact ⟨v ∘ e, fun o => hv (e o),hli.comp e e.injective⟩

/-- The corresponding genuine mixed exit with its distinct width gates. -/
theorem actualMixedIncidence145 (h : Strict a b c) (hlong : L a b < c)
    (T : ConormalWord133 (expected a b c) a b c)
    (hT : ∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T)
    (hTc : ∀ z, IsConormal133 z (eval z ∘ T))
    (w : Word133 (expected a b c) a b c) (hw : WordEquivariant133 w)
    (hk : WordInKernel133 w) (hwitness : FirstWitness133 w)
    (f : Fin p ↪ Fin (expected a b c)) (s : Fin k ↪ Fin (expected a b c))
    (t : Fin (p+k) ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c))
    (ht : Set.range t = Set.range f ∪ Set.range s) (hsep : ∀ i, s i ∉ Set.range f)
    (hcover : Set.range out = (Set.range t)ᶜ)
    (ha : p+2 ≤ a) (hb : p+2*(k-1) < b) (hd : p+m ≤ b) (hρ : 0 < ρ) (hN : ρ ≤ N)
    (hsize : H+ρ ≤ p*m+k)
    (hD : Contact.Generic (fun z => ∀ i, m ≤ finrank ℂ (ProjectedContact133 z (eval z ∘ T) (f i))))
    (hH : Contact.Generic (fun z => finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H)) :
    Contact.Generic (fun z : Fin (expected a b c) × (Fin a ⊕ Fin b) → ℂ =>
      FullIncidence (expected a b c+H) ρ (((H+ρ)*(a+b-2) : ℕ) : ℝ)
        (fun t j i => z (t,.inr j) * z (t,.inl i)) (fun t i => z (out t,.inl i))) := by
  obtain ⟨l,hl,hP⟩ := actualMixedFromHessian142 h hlong T hT hTc w hw hk hwitness
    ha hb hd hsize f s hsep t ht hD
  have hR := actual_radial_open132 (c := c) (strict_radial_room132 h)
  have hpa := h.first
  exact true_packet_full_incidence_uniform140 T hT ⟨0,by omega⟩ t l hl out hcover
    hρ hN rfl hP (hR.and hH)

#print axioms actualPureIncidence145
#print axioms actualMixedIncidence145
end
end RectangularH3.FortyEight.Mixed
