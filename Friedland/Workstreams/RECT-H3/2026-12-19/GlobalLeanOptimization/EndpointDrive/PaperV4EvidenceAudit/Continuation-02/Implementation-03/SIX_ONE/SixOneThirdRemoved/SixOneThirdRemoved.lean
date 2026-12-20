import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
namespace SixOneThirdRemoved
open scoped BigOperators
open Function Matrix
noncomputable section
variable {G C L I : Type*} [Fintype G] [DecidableEq G]

def removed (R : G → Set L) (z : L → C → ℂ) (g : G) : Submodule ℂ (C → ℂ) :=
  Submodule.span ℂ (z '' R g)

def thirdQ (R : G → Set L) (z : L → C → ℂ) :
    (G × C → ℂ) →ₗ[ℂ] ((g : G) → (C → ℂ) ⧸ removed R z g) where
  toFun := fun t g => (removed R z g).mkQ (fun c => t (g,c))
  map_add' := by intro u v; funext g; exact map_add _ _ _
  map_smul' := by intro a t; funext g; exact map_smul ((removed R z g).mkQ) a (fun c => t (g,c))

def stripe (g : G) : (C → ℂ) →ₗ[ℂ] (G × C → ℂ) where
  toFun := fun f p => if p.1 = g then f p.2 else 0
  map_add' := by intro u v; funext p; by_cases h : p.1=g <;> simp [h]
  map_smul' := by intro a f; funext p; by_cases h : p.1=g <;> simp [h]

theorem thirdQ_kernel (R : G → Set L) (z : L → C → ℂ)
    (O : (I → ℂ) →ₗ[ℂ] (G × C → ℂ)) (t : G × C → ℂ)
    (ht : thirdQ R z t = 0)
    (hcol : ∀ g j, j ∈ R g → ∃ w, O w = stripe g (z j)) :
    ∃ w, O w = t := by
  have hslice (g : G) : (fun c => t (g,c)) ∈ removed R z g := by
    have e : (removed R z g).mkQ (fun c => t (g,c)) = 0 := congrFun ht g
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
  have hspan (g : G) : removed R z g ≤ (LinearMap.range O).comap (stripe g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact hcol g j hj
  have hsum := (LinearMap.range O).sum_mem (t := Finset.univ) (fun g _ =>
    (show stripe g (fun c => t (g,c)) ∈ LinearMap.range O from hspan g (hslice g)))
  have he : ∑ g, stripe g (fun c => t (g,c)) = t := by
    funext ⟨g,c⟩
    simp only [Finset.sum_apply, stripe, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single g]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  rw [he] at hsum
  exact hsum
end
end SixOneThirdRemoved
#print axioms SixOneThirdRemoved.thirdQ_kernel
