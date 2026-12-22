import ContactOpen
import SplitRaw26

namespace RectangularH3.Split26
open MvPolynomial
variable {I J K R A B C : Type*}

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

noncomputable def Mat {σ : Type*} (f : Par I J K R A B C → σ) :
    Matrix (Row I J K) (Col I J K R A B C) (MvPolynomial σ ℂ) :=
  matrix (MvPolynomial.X ∘ f)

@[simp] theorem map_eval {σ : Type*} (f : Par I J K R A B C → σ) (v : σ → ℂ) :
    (Mat f).map (eval v) = matrix (v ∘ f) := by
  ext r c
  rcases r with ⟨i,j,k⟩
  rcases c with ⟨t,u|d|w⟩|⟨t,u⟩|⟨t,d⟩|⟨t,w⟩ <;>
    simp only [Matrix.map_apply, Mat, matrix, x, y, z, Function.comp_apply] <;> split <;> simp

variable [Fintype I] [Fintype J] [Fintype K] [Fintype R] [Fintype A] [Fintype B] [Fintype C]

theorem generic {σ : Type*} (f : Par I J K R A B C ↪ σ)
    (h : Realized I J K R A B C) : Contact.Generic (fun p : σ → ℂ => At (p ∘ f)) := by
  have hh : ∃ p : σ → ℂ, Function.Surjective (((Mat f).map (eval p)).mulVec) := by
    rcases h with ⟨q, hq⟩
    let p := Function.extend f q (fun _ => 0)
    refine ⟨p, ?_⟩
    rw [map_eval]
    have he : p ∘ f = q := by
      funext t
      change Function.extend f q (fun _ => 0) (f t) = q t
      exact f.injective.extend_apply q (fun _ => 0) t
    rw [he]
    exact hq
  have hg := Contact.generic_surjective (Mat f) hh
  simpa only [map_eval, At] using hg

#print axioms generic
end RectangularH3.Split26
