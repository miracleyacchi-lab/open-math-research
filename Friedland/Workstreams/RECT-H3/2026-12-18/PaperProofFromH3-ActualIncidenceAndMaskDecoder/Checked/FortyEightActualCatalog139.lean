import FortyEightMixedCatalog136
import FortyEightActualFullIncidence139

/-! The existing checked catalogue applies directly to the literal outside incidence on full triple marks. -/
namespace RectangularH3.FortyEight
open Matrix Set Module Mixed
noncomputable section
variable {I : Type*} [Finite I] {a b c₃ r n q q₀ a₀ Q : ℕ}

theorem no_actual_catalog_incidence139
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
    ¬ Contact.Generic (fun z : Marks r a b c₃ → ℂ =>
      LinearIndependent ℂ (fun l => radial (xAt z l) (yAt z l)) ∧
        ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
          ∃ (T : TensorIndex a b c₃ → ℂ) (A : Matrix (Fin (N i)) (Fin (ρ i)) ℂ),
            FullSpark134 A ∧ finrank ℂ (jointProjectedContact133 z T) = H i ∧
            (finrank ℂ (outsideIncidence134 z T (outside i) A) : ℝ) ≤ budget i) := by
  intro hActual
  exact no_owner_catalog_incidence136 hb hnb m e hm ha hq hq₀ ha₀ hQ H N ρ budget
    outside hT c hc hn scale hs hPi hGeometry
    (actual_generic_full_incidence139 H N ρ budget outside hActual)

#print axioms no_actual_catalog_incidence139
end
end RectangularH3.FortyEight
