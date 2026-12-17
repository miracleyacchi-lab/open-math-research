import FortyEightOwnerCode136
import FortyEightSupportNecessary135

/-! Final owner-local sample comparison with a single minimizing subcode. -/
namespace RectangularH3.FortyEight
open Module Submodule Set
open scoped BigOperators Pointwise
noncomputable section
variable {A L : Type*} [Fintype A] {b n q₀ a₀ : ℕ}

theorem owner_mixed_necessary136
    (hb : 0<b) (hnb : n+1≤b)
    (owner : L → Fin b) {N ρ : ℕ} (x : Fin N ↪ L)
    (m : Fin b → ℕ) (roster : ∀ j, Fin (m j) → L)
    (hRoster : ∀ j i, owner (roster j i) = j)
    (z : L × A → ℂ) (hz : AlgebraicIndependent ℚ z)
    (hli : ∀ j, LinearIndependent ℂ (fun i a => z (roster j i,a)))
    (C : Fin b → Submodule ℂ (Dual ℂ (A → ℂ)))
    (hC : ∀ j, C j ≤ (Submodule.span ℂ
      (range fun (i : Fin (m j)) (a : A) => z (roster j i,a))).dualAnnihilator)
    (Q : ℕ) (hQ : ∀ j, Fintype.card A - m j ≤ Q)
    (hProduct : ∀ e : OrderedOwners133 (n+1) b,
      (lowChoices132 (n+1) q₀ a₀).card ≤ finrank ℂ (productSpace (fun t => C (e t))) +
        (lowChoices132 n q₀ a₀).card * ∑ t, (Fintype.card A - m (e t) - finrank ℂ (C (e t))))
    (hq : 0<q₀) (ha : 0<a₀)
    (hN : 0<N) (hρ : 0<ρ)
    (code : Submodule ℂ (Fin N → ℂ)) (hrank : finrank ℂ code = ρ)
    (hsupp : ∀ W : Submodule ℂ (Fin N → ℂ), W ≤ code →
      ∀ S : Finset (Fin N), (∀ w ∈ W, ∀ i ∉ S, w i = 0) →
        N * finrank ℂ W ≤ ρ * S.card)
    (D : Fin b → Submodule ℂ (Fin N → ℂ))
    (hD : ∀ j (g : C j), (fun i => g.val (fun a => z (x i,a))) ∈ D j)
    (P : ℝ) (hcost : colRank D code ≤ P)
    (hT : 0 < sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
      ((lowChoices132 n q₀ a₀).card : ℝ) (∑ j, ((Fintype.card A - m j - finrank ℂ (C j) : ℕ) : ℝ)) N) :
    MixedNecessary134 (n+1) (ρ : ℝ) (distinctProbability133 ℝ (n+1) b)
      (sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
        ((lowChoices132 n q₀ a₀).card : ℝ) (∑ j, ((Fintype.card A - m j - finrank ℂ (C j) : ℕ) : ℝ)) N)
      ((((n+1 : ℕ):ℝ)/b)*(Q : ℝ)*(∑ j, ((Fintype.card A - m j - finrank ℂ (C j) : ℕ) : ℝ)))
      (P/((b:ℝ)*ρ)) := by
  refine supported_code_mixed_necessary135 hb hnb hρ code hrank hsupp D hcost ?_
  intro W hW w S hw hS hbound
  have hh : (S.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show S.card ≤ N by simpa only [Fintype.card_fin] using S.card_le_univ)
  exact owner_sample_to_code136 hb hnb S owner x m roster hRoster z hz hli C hC
    W w hw (fun i hi => (hS i).mp hi) D hD Q hQ hProduct hq ha
    (Nat.cast_pos.mpr hN) hh hbound hT

#print axioms owner_mixed_necessary136
end
end RectangularH3.FortyEight
