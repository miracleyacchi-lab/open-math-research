import LimitRepairG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [Fintype K]
omit [Fintype K] in
/-- Use an actual donor linear relation at each finite perturbed Jacobian.
It matters that the same combination annihilates the base point, and
that the η-shifts are the derivatives of those exact columns. -/
theorem donor_section (S : ℂ → Submodule ℂ (K → ℂ))
    (base shift : I → K → ℂ) (d : I → ℂ) (v : K → ℂ)
    (hactual : ∀ i η, η ≠ 0 → base i + η • shift i ∈ S η)
    (hbase : ∑ i, d i • base i = 0)
    (hshift : ∑ i, d i • shift i = v) :
    ∀ η, η ≠ 0 → η • v ∈ S η := by
  intro η hη
  have h := (S η).sum_mem (t := Finset.univ)
    (fun i _ => (S η).smul_mem (d i) (hactual i η hη))
  have he : (∑ i, d i • (base i + η • shift i)) =
      (∑ i, d i • base i) + η • ∑ i, d i • shift i := by
    simp_rw [smul_add,Finset.sum_add_distrib,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  rwa [he,hbase,hshift,zero_add] at h

theorem repair_by_donors (S : ℂ → Submodule ℂ (K → ℂ))
    (base shift : I → K → ℂ) (d : J → I → ℂ) (v : J → K → ℂ)
    (hactual : ∀ i η, η ≠ 0 → base i + η • shift i ∈ S η)
    (hbase : ∀ j, ∑ i, d j i • base i = 0)
    (hshift : ∀ j, ∑ i, d j i • shift i = v j)
    (hfull : Submodule.span ℂ (Set.range base) ⊔ Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ η : ℂ, η ≠ 0 ∧ S η = ⊤ :=
  limit_repair S base shift v hactual
    (fun j => donor_section S base shift (d j) (v j) hactual (hbase j) (hshift j)) hfull
#print axioms repair_by_donors
end
end RectangularH3.G59
