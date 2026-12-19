import WideActualOrderedStars

namespace RectangularH3.Packet
open Filter Topology
noncomputable section
variable {a b c r : ℕ}

private theorem star_box_last_add (u : Coords a) (v : Coords b) (p q : Coords c) :
    box u v (p+q) = box u v p + box u v q := by
  ext k
  simp only [box,Pi.add_apply]
  ring

private theorem star_box_middle_sub (u : Coords a) (v w : Coords b) (p : Coords c) :
    box u (v-w) p = box u v p - box u w p := by
  ext k
  simp only [box,Pi.sub_apply]
  ring

private theorem star_box_middle_smul (u : Coords a) (v : Coords b) (p : Coords c) (a' : ℂ) :
    box u (a' • v) p = a' • box u v p := by
  ext k
  simp only [box,Pi.smul_apply,smul_eq_mul]
  ring

private theorem box_tendsto {v : ℂ → Coords a} {w : ℂ → Coords b} {v₀ w₀}
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 v₀)) (hw : Tendsto w (𝓝[≠] 0) (𝓝 w₀))
    (p : Coords c) :
    Tendsto (fun η => box (v η) (w η) p) (𝓝[≠] 0) (𝓝 (box v₀ w₀ p)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  exact (tendsto_pi_nhds.mp hv k.1).mul
    ((tendsto_pi_nhds.mp hw k.2.1).mul tendsto_const_nhds)

/-- B1/O1: separated bridge rows are limits of actual selected star rows
minus the corresponding owner's ordinary arm. The endpoints are evaluated
at the original (possibly collapsed) first and second vectors. -/
theorem wide_shared_separates (x : ℂ → ListOf r a) (y : ℂ → ListOf r b)
    (x₀ : ListOf r a) (y₀ : ListOf r b) (Z P : ListOf r c) (e : Fin r → ℕ)
    (i j α β : Fin r) (hZ : Z i = Z j) (he : e i < e j) (hP : P i = Z α + Z β)
    (hx : ∀ k, Tendsto (fun t => x t k) (𝓝[≠] 0) (𝓝 (x₀ k)))
    (hy : ∀ k, Tendsto (fun t => y t k) (𝓝[≠] 0) (𝓝 (y₀ k)))
    (hα : x₀ i = x₀ α) (hβ : y₀ i = y₀ β) :
    let S := limitRows (fun t => wideOrderedRows (x t) (y t) Z P e)
    box (x₀ i) (y₀ j) (Z β) ∈ S ∧ box (x₀ j) (y₀ i) (Z α) ∈ S := by
  dsimp only
  constructor
  · refine ⟨fun t => box (x t i) (y t j) (P i) - box (x t α) (y t j) (Z α),
      ?_, Eventually.of_forall fun t => ?_⟩
    · simpa [hP,star_box_last_add,hα,add_sub_cancel_left]
        using (box_tendsto (hx i) (hy j) (P i)).sub (box_tendsto (hx α) (hy j) (Z α))
    · apply (wideOrderedRows (x t) (y t) Z P e).sub_mem
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,j,hZ,he,Or.inl rfl⟩)
      · exact Submodule.mem_sup_left (middle_mem (x t) (y t) Z α (y t j))
  · refine ⟨fun t => box (x t j) (y t i) (P i) - box (x t j) (y t β) (Z β),
      ?_, Eventually.of_forall fun t => ?_⟩
    · simpa [hP,star_box_last_add,hβ,add_sub_cancel_right]
        using (box_tendsto (hx j) (hy i) (P i)).sub (box_tendsto (hx j) (hy β) (Z β))
    · apply (wideOrderedRows (x t) (y t) Z P e).sub_mem
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,j,hZ,he,Or.inr rfl⟩)
      · exact Submodule.mem_sup_left (first_mem (x t) (y t) Z β (x t j))

/-- Ordinary rows involving the collapsed first factor are normalized by
the same owner's arm, not dropped or declared independent. -/
theorem wide_shared_normalized_first (x : ℂ → ListOf r a) (y : ℂ → ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (i α : Fin r) (v : Coords a)
    (w : ℂ → Coords b) (w₀ : Coords b)
    (haff : ∀ t, x t i - x t α = t • v)
    (hw : Tendsto w (𝓝[≠] 0) (𝓝 w₀))
    (hor : ∀ᶠ t in 𝓝[≠] (0 : ℂ), box (x t i) (w t) (Z α) ∈ wideOrderedRows (x t) (y t) Z P e) :
    box v w₀ (Z α) ∈ limitRows (fun t => wideOrderedRows (x t) (y t) Z P e) := by
  refine ⟨fun t => box v (w t) (Z α), box_tendsto tendsto_const_nhds hw _, ?_⟩
  refine (hor.and punctured_ne_zero).mono fun t ⟨h,hn⟩ => ?_
  let S := wideOrderedRows (x t) (y t) Z P e
  have h' : box (x t i) (w t) (Z α) - box (x t α) (w t) (Z α) ∈ S :=
    S.sub_mem h (Submodule.mem_sup_left (middle_mem (x t) (y t) Z α (w t)))
  rw [← box_sub,haff,box_smul] at h'
  simpa only [inv_smul_smul₀ hn] using S.smul_mem t⁻¹ h'

/-- The transposed normalization uses the same actual second-axis path. -/
theorem wide_shared_normalized_second (x : ℂ → ListOf r a) (y : ℂ → ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (i β : Fin r) (w : Coords b)
    (v : ℂ → Coords a) (v₀ : Coords a)
    (haff : ∀ t, y t i - y t β = t • w)
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 v₀))
    (hor : ∀ᶠ t in 𝓝[≠] (0 : ℂ), box (v t) (y t i) (Z β) ∈ wideOrderedRows (x t) (y t) Z P e) :
    box v₀ w (Z β) ∈ limitRows (fun t => wideOrderedRows (x t) (y t) Z P e) := by
  refine ⟨fun t => box (v t) w (Z β), box_tendsto hv tendsto_const_nhds _, ?_⟩
  refine (hor.and punctured_ne_zero).mono fun t ⟨h,hn⟩ => ?_
  let S := wideOrderedRows (x t) (y t) Z P e
  have h' : box (v t) (y t i) (Z β) - box (v t) (y t β) (Z β) ∈ S :=
    S.sub_mem h (Submodule.mem_sup_left (first_mem (x t) (y t) Z β (v t)))
  rw [← star_box_middle_sub,haff,star_box_middle_smul] at h'
  simpa only [inv_smul_smul₀ hn] using S.smul_mem t⁻¹ h'

theorem wide_grid_of_shared_limit (x : ℂ → ListOf r a) (y : ℂ → ListOf r b)
    (Z P : ListOf r c) (e : Fin r → ℕ) (he : ∀ i, 0 < e i)
    (hspan : limitRows (fun t => wideOrderedRows (x t) (y t) Z P e) = ⊤) :
    GridSpan a b c r := by
  obtain ⟨τ,_,hτ⟩ := exists_top hspan
  exact wide_grid_of_ordered_rows (x τ) (y τ) Z P e he hτ

#print axioms wide_shared_separates
#print axioms wide_shared_normalized_first
#print axioms wide_shared_normalized_second
#print axioms wide_grid_of_shared_limit
end
end RectangularH3.Packet
