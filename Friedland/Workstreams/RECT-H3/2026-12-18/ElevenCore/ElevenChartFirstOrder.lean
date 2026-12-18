import ElevenGrassmannChart

namespace RectangularH3.ElevenCore

variable {A B : Type*} [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- If the perturbed first projection is invertible, its graph coordinate
is the second projection composed with that inverse. The identity below
isolates the quadratic remainder without differentiating an inverse. -/
theorem graph_chart_first_order
    (U : A →ₗ[ℂ] A) (W : A →ₗ[ℂ] B) (t : ℂ)
    (e : A ≃ₗ[ℂ] A)
    (he : e.toLinearMap = LinearMap.id + t • U) :
    let L := (t • W).comp e.symm.toLinearMap
    L = t • W - t • L.comp U := by
  dsimp
  let L := (t • W).comp e.symm.toLinearMap
  have hcomp : L.comp e.toLinearMap = t • W := by
    ext a
    simp [L]
  rw [he] at hcomp
  have hsum : L + t • L.comp U = t • W := by
    ext a
    have hh := LinearMap.congr_fun hcomp a
    simpa [LinearMap.comp_apply, map_add, map_smul] using hh
  change L = t • W - t • L.comp U
  exact eq_sub_of_add_eq hsum

/-- Explicit second-order remainder, valid at every invertible chart
parameter. In particular the formal linear coefficient is W. -/
theorem graph_chart_quadratic_remainder
    (U : A →ₗ[ℂ] A) (W : A →ₗ[ℂ] B) (t : ℂ)
    (e : A ≃ₗ[ℂ] A)
    (he : e.toLinearMap = LinearMap.id + t • U) :
    (t • W).comp e.symm.toLinearMap =
      t • W - (t*t) • ((W.comp e.symm.toLinearMap).comp U) := by
  have h := graph_chart_first_order U W t e he
  dsimp at h
  calc
    _ = t • W - t • (((t • W).comp e.symm.toLinearMap).comp U) := h
    _ = _ := by
      congr 1
      ext a
      simp [LinearMap.comp_apply, smul_smul]

#print axioms graph_chart_first_order
#print axioms graph_chart_quadratic_remainder

end RectangularH3.ElevenCore
