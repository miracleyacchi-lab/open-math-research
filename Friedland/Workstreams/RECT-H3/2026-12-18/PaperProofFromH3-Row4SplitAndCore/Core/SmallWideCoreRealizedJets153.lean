import SmallWideCoreChartJets153
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial Filter
open scoped Topology
noncomputable section
variable {r s w : ℕ}

def at153 {m n : Type*} (t : ℂ) (P : Matrix m n P153) : Matrix m n ℂ :=
  P.map (Polynomial.evalRingHom t)

theorem surjective_near153 (W : Matrix (Fin w) (Fin s) P153)
    (h : Function.Surjective (atZero153 W).mulVec) :
    ∀ᶠ t : ℂ in 𝓝 0, Function.Surjective (at153 t W).mulVec := by
  classical
  obtain ⟨C,hC⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let D : Matrix (Fin w) (Fin w) P153 := W * C.map Polynomial.C
  have he (t : ℂ) : at153 t D = at153 t W * C := by
    change (W * C.map Polynomial.C).map _ = _
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp
  have hd0 : D.det.eval 0 ≠ 0 := by
    change (Polynomial.evalRingHom (0 : ℂ)) D.det ≠ 0
    rw [(Polynomial.evalRingHom (0 : ℂ)).map_det]
    change (at153 0 D).det ≠ 0
    rw [he, show at153 0 W = atZero153 W from rfl, hC, Matrix.det_one]
    exact one_ne_zero
  have hct : ContinuousAt (fun t => D.det.eval t) 0 :=
    (D.det.hasDerivAt 0).continuousAt
  filter_upwards [hct.eventually_ne hd0] with t ht
  have hu : IsUnit ((at153 t W * C).det) := by
    change (Polynomial.evalRingHom t) D.det ≠ 0 at ht
    rw [(Polynomial.evalRingHom t).map_det] at ht
    change (at153 t D).det ≠ 0 at ht
    rw [he] at ht
    exact isUnit_iff_ne_zero.mpr ht
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨C * (at153 t W * C)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]

/-- Compatible velocity on a polynomial radial curve is realized by a
local curve of exact quotients, and not just by abstract kernel data. -/
theorem core_exact_derivative153 (B : Matrix (Fin s) (Fin r) P153)
    (J : Matrix (Fin r) (Fin s) ℂ) (F Q : Matrix (Fin w) (Fin s) ℂ)
    (hdim : r+w=s)
    (hJ : J * atZero153 B = 1)
    (hF : F * atZero153 B = 0)
    (hSurj : Function.Surjective F.mulVec)
    (hQ : Q * atZero153 B + F * jet153 B = 0) :
    ∃ W : Matrix (Fin w) (Fin s) P153,
      atZero153 W = F ∧ (∀ i j, HasDerivAt (fun t => (at153 t W) i j) (Q i j) 0) ∧
      (∀ᶠ t : ℂ in 𝓝 0,
        LinearIndependent ℂ (at153 t B)ᵀ.row ∧
        Function.Surjective (at153 t W).mulVec ∧
        LinearMap.ker (at153 t W).mulVecLin =
          Submodule.span ℂ (Set.range (at153 t B)ᵀ.row)) := by
  obtain ⟨W,hW,hWB,hjet⟩ := core_polynomial_jet153 B J F Q hJ hF hQ
  have hBt : Function.Surjective (atZero153 Bᵀ).mulVec := by
    apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    refine ⟨Jᵀ, ?_⟩
    simpa only [atZero153, Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_map]
      using congrArg Matrix.transpose hJ
  refine ⟨W,hW,?_,?_⟩
  · intro i j
    rw [← hjet]
    exact core_jet_actual_deriv153 W i j
  filter_upwards [surjective_near153 W (hW.symm ▸ hSurj), surjective_near153 Bᵀ hBt] with t hf hb
  have hb' : Function.Surjective (at153 t B)ᵀ.mulVec := hb
  have hfB : at153 t W * ((at153 t B)ᵀ)ᵀ = 0 := by
    rw [Matrix.transpose_transpose]
    have h := congrArg (at153 t) hWB
    change (W * B).map (Polynomial.evalRingHom t) = (0 : Matrix (Fin w) (Fin r) P153).map (Polynomial.evalRingHom t) at h
    rw [Matrix.map_mul, Matrix.map_zero _ (Polynomial.evalRingHom t).map_zero] at h
    exact h
  obtain ⟨hi,hk⟩ := exact_core_chart151 _ _ hdim hb' hf hfB
  exact ⟨hi,hf,hk⟩

#print axioms core_exact_derivative153
end
end RectangularH3.FortyEight.SmallWide
