import Target
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace RectangularH3.Four.V24
open scoped BigOperators Matrix Polynomial
open Polynomial
noncomputable section

/-- V24 §6.12: at pairwise distinct chosen roots all adjugate coordinates
are divisible by the entire determinant, and not merely by one root. -/
theorem poly_matrix_image_of_simple_root_checks1338 {l n : ℕ}
    (M : Matrix (Fin l) (Fin l) ℂ[X]) (f : Fin l→ℂ[X])
    (t : Fin n→ℂ) (ht : Function.Injective t)
    (α : ℂ) (hα : α≠0)
    (hdet : M.det = C α * (∏ i : Fin n, (X - C (t i))))
    (hEval : ∀i,∃g : Fin l→ℂ, M.map (evalRingHom (t i))*ᵥg =
      fun j=>(f j).eval (t i)) :
    ∃ g : Fin l→ℂ[X], M*ᵥg=f := by
  classical
  let D : ℂ[X] := ∏ i : Fin n, (X - C (t i))
  have hD : D≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>X_sub_C_ne_zero (t i)
  have hδ : M.det≠0 := by
    rw [hdet]
    exact mul_ne_zero (C_ne_zero.mpr hα) hD
  have hAdj (i : Fin n) (j : Fin l) : ((M.adjugate *ᵥ f) j).eval (t i)=0 := by
    let E := evalRingHom (t i)
    have hdetE : E M.det=0 := by
      rw [hdet,map_mul,map_prod]
      have hz : (∏ k : Fin n,E (X - C (t k)))=0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [E]
      rw [hz,mul_zero]
    have hdE : (M.map E).det=0 := by
      exact (RingHom.map_det E M).symm.trans hdetE
    obtain ⟨g,hg⟩:=hEval i
    have ha : M.adjugate.map E=(M.map E).adjugate := RingHom.map_adjugate E M
    change E ((M.adjugate*ᵥf) j)=0
    rw [RingHom.map_mulVec,ha]
    change ((M.map E).adjugate *ᵥ (fun k=>(f k).eval (t i))) j=0
    rw [←hg,Matrix.mulVec_mulVec,Matrix.adjugate_mul,hdE,zero_smul,Matrix.zero_mulVec]
    rfl
  have hdiv (j : Fin l) : D ∣ (M.adjugate*ᵥf) j := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ u _ hne
      exact pairwise_coprime_X_sub_C ht hne
    · intro i _
      exact (dvd_iff_isRoot).mpr (hAdj i j)
  have hδdiv (j : Fin l) : M.det ∣ (M.adjugate*ᵥf) j := by
    obtain ⟨g,hg⟩:=hdiv j
    refine ⟨C α⁻¹*g,?_⟩
    have hunit : C α*C α⁻¹=1 := by
      rw [←map_mul,mul_inv_cancel₀ hα,map_one]
    rw [hdet,hg]
    change D*g=(C α*D)*(C α⁻¹*g)
    calc
      D*g=(C α*C α⁻¹)*(D*g) := by rw [hunit,one_mul]
      _= _ := by ring
  choose g hg using hδdiv
  have hfg : M.adjugate*ᵥf=M.det • g := by
    funext j
    exact hg j
  have hh := congrArg M.mulVec hfg
  rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_smul] at hh
  refine ⟨g,?_⟩
  funext j
  exact mul_left_cancel₀ hδ (congrFun hh j).symm

/-- The converse does not need any determinant assumption. -/
theorem poly_matrix_root_checks_of_image1338 {l n : ℕ}
    (M : Matrix (Fin l) (Fin l) ℂ[X]) (f g : Fin l→ℂ[X])
    (t : Fin n→ℂ) (hg : M*ᵥg=f) :
    ∀ i, ∃ u : Fin l→ℂ, M.map (evalRingHom (t i))*ᵥu =
      fun j=>(f j).eval (t i) := by
  intro i
  refine ⟨fun j=>(g j).eval (t i),?_⟩
  funext j
  have he := congrArg (fun v : Fin l→ℂ[X] => (v j).eval (t i)) hg
  exact (RingHom.map_mulVec (evalRingHom (t i)) M g j).symm.trans he

#print axioms poly_matrix_image_of_simple_root_checks1338
#print axioms poly_matrix_root_checks_of_image1338
end
end RectangularH3.Four.V24
