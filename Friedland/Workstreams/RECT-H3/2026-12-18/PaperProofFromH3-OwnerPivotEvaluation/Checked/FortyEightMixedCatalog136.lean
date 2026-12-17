import FortyEightMixedGlobal136
import FortyEightAllMixedRows134

/-! Glue the balanced limit and post-specialization estimate at one
literal owner configuration. -/
namespace RectangularH3.FortyEight
open Matrix Set Module
noncomputable section
variable {I : Type*} [Finite I] {a b r n q q₀ a₀ Q : ℕ}

theorem no_owner_catalog_incidence136
    (hb : 0<b) (hnb : n+1≤b)
    (m : Fin b → ℕ) (e : Roster136 m ≃ Fin r) (hm : ∀ j, m j+q≤a)
    (ha : a₀ ≤ a) (hq : q₀ ≤ q) (hq₀ : 0<q₀) (ha₀ : 0<a₀)
    (hQ : ∀ j, a-m j≤Q)
    (H N ρ : I → ℕ) (budget : I → ℝ)
    (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hT : ∀ i, 0<ρ i → ρ i≤N i →
      0 < sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
        ((lowChoices132 n q₀ a₀).card : ℝ) (H i) (N i))
    (c : MixedRow134) (hc : c ∈ allMixedRows134) (hn : c.n = n+1)
    (scale : ℝ) (hs : 0 < scale)
    (hPi : c.pi.val ≤ distinctProbability133 ℝ (n+1) b)
    (hGeometry : ∀ i, 0<ρ i → ρ i≤N i →
      (ρ i : ℝ) ≤ c.rho.val * scale ∧
      c.T.val * scale ≤ sampleTstar133 (n+1) b
        ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
        ((lowChoices132 n q₀ a₀).card : ℝ) (H i) (N i) ∧
      (((n+1 : ℕ):ℝ)/b)*(Q : ℝ)*(H i) ≤ c.cost.val * scale ∧
      budget i/((b:ℝ)*ρ i) ≤ c.right.val) :
    ¬ Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r + H i) (ρ i) (budget i)
        (fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
        (fun u k => z (outside i u,Sum.inl k))) := by
  apply no_owner_mixed_incidence136 hb hnb m e hm ha hq hq₀ ha₀ hQ H N ρ budget outside hT
  intro i hi hin
  obtain ⟨hr,ht,hcst,hrt⟩ := hGeometry i hi hin
  have he := allMixedRows134_excludes c hc hs hr hPi ht hcst hrt
  rwa [hn] at he

#print axioms no_owner_catalog_incidence136
end
end RectangularH3.FortyEight
