import MixedPencil
import PencilCauchy
import Mathlib.Tactic.FieldSimp

namespace RectangularH3.OneSided
open scoped Matrix BigOperators
noncomputable section
variable {T : Type*} [Fintype T] [DecidableEq T]

def cauchyPrime (u v : T → ℂ) : Matrix T T ℂ :=
  Matrix.of fun i j => (u j-v i)⁻¹

def doubleCorrected (u v : T → ℂ) (s : ℂ) : Matrix T T ℂ :=
  Matrix.of fun i j => (u j-v i)⁻¹ - 2*(s-v i)⁻¹

theorem cauchy_prime_det (u v : T → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : ∀ j i, u j ≠ v i) :
    (cauchyPrime u v).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : (cauchyPrime u v).mulVec (x-y)=0 := by rw [Matrix.mulVec_sub,hxy,sub_self]
  funext j
  apply Packing.cauchy_kernel u (fun i => -v i) hu
    (fun _ _ h => hv (neg_injective h))
    (fun j i => by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr (hd j i))
    (by rfl) (x-y) ?_ j
  intro i
  simpa [cauchyPrime,Matrix.mulVec,dotProduct,div_eq_mul_inv,mul_comm,← sub_eq_add_neg,
    add_comm] using congrFun hz i

/-- Both corrected Cauchy matrices are invertible at one exact spare
slope, without a continuity or numerical large-slope assumption. -/
theorem exists_double_corrected_slope (u v₀ v₁ : T → ℂ)
    (hu : Function.Injective u) (hv₀ : Function.Injective v₀) (hv₁ : Function.Injective v₁)
    (hd₀ : ∀ j i, u j ≠ v₀ i) (hd₁ : ∀ j i, u j ≠ v₁ i) (avoid : Finset ℂ) :
    ∃ s : ℂ, s ∉ avoid ∧ (∀ i, s ≠ v₀ i) ∧ (∀ i, s ≠ v₁ i) ∧
      IsUnit (doubleCorrected u v₀ s) ∧ IsUnit (doubleCorrected u v₁ s) := by
  classical
  let B (v : T → ℂ) : Matrix T T ℂ := Matrix.of fun i j => -(v i)*(u j-v i)⁻¹ - 2
  obtain ⟨s,hs,h₀,h₁⟩ := two_monic_pencils (cauchyPrime u v₀) (cauchyPrime u v₁)
    (B v₀) (B v₁) (cauchy_prime_det u v₀ hu hv₀ hd₀)
    (cauchy_prime_det u v₁ hu hv₁ hd₁) (avoid ∪ (Finset.univ.image v₀) ∪ (Finset.univ.image v₁))
  simp only [Finset.mem_union,not_or,Finset.mem_image,Finset.mem_univ,true_and] at hs
  have hv0 (i : T) : s ≠ v₀ i := fun h => hs.1.2 ⟨i,h.symm⟩
  have hv1 (i : T) : s ≠ v₁ i := fun h => hs.2 ⟨i,h.symm⟩
  have unit (v : T → ℂ) (hv : ∀ i,s≠v i)
      (h : (s • cauchyPrime u v+B v).det≠0) : IsUnit (doubleCorrected u v s) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply h
    have fact : s • cauchyPrime u v+B v =
        Matrix.diagonal (fun i => s-v i) * doubleCorrected u v s := by
      ext i j
      simp only [cauchyPrime,B,doubleCorrected,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.of_apply,Matrix.diagonal_mul]
      field_simp [sub_ne_zero.mpr (hv i)]
      ring
    rw [fact,Matrix.det_mul,hz,mul_zero]
  exact ⟨s,hs.1.1,hv0,hv1,unit v₀ hv0 h₀,unit v₁ hv1 h₁⟩

#print axioms exists_double_corrected_slope
end
end RectangularH3.OneSided
