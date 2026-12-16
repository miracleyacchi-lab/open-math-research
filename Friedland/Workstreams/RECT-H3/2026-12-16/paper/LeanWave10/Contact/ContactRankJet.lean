import ContactBorderIdentity
import ContactSchurPivot

namespace RectangularH3.Contact
open Polynomial
open scoped Matrix
variable {K I J H : Type*} [Field K] [Fintype J] [Fintype H]

theorem kernel_lift_of_two_coefficients
    (M₀ M₁ : Matrix I J K) (d₀ d₁ : K)
    (L₀ L₁ : Matrix I H K) (R₀ R₁ : Matrix H J K)
    (hd : d₀ ≠ 0) (h₀ : d₀ • M₀ = L₀ * R₀)
    (h₁ : d₁ • M₀ + d₀ • M₁ = L₁ * R₀ + L₀ * R₁)
    (hL : Function.Injective L₀.mulVec) (hR : Function.Surjective R₀.mulVec)
    (x : J → K) (hx : M₀.mulVec x = 0) :
    ∃ y : J → K, M₁.mulVec x = M₀.mulVec y := by
  have h0x := congrArg (fun P : Matrix I J K => P.mulVec x) h₀
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hx,smul_zero] at h0x
  have hrx : R₀.mulVec x = 0 := hL (h0x.symm.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨y,hy⟩ := hR (R₁.mulVec x)
  have h0y := congrArg (fun P : Matrix I J K => P.mulVec y) h₀
  simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hy] at h0y
  have h1x := congrArg (fun P : Matrix I J K => P.mulVec x) h₁
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,hx,hrx,
    smul_zero,Matrix.mulVec_zero,zero_add] at h1x
  exact ⟨y,smul_right_injective _ hd (h1x.trans h0y.symm)⟩

omit [Fintype J] [Fintype H] in
theorem evalMatrix_add (t : K) (M N : Matrix I J K[X]) :
    evalMatrix t (M + N) = evalMatrix t M + evalMatrix t N := by
  ext i j
  simp [Matrix.map_apply,eval_add]

omit [Fintype J] [Fintype H] in
theorem jetMatrix_add (t : K) (M N : Matrix I J K[X]) :
    jetMatrix t (M + N) = jetMatrix t M + jetMatrix t N := by
  ext i j
  simp [Matrix.map_apply,derivative_add,eval_add]

/-- Only the value and first derivative of the bordered residual need
vanish. No polynomial arc contained in the determinantal locus is assumed. -/
theorem kernel_lift_of_vanishing_residual_jet
    (t : K) (M E : Matrix I J K[X]) (d : K[X])
    (L : Matrix I H K[X]) (R : Matrix H J K[X])
    (hd : d.eval t ≠ 0) (hchart : d • M = L * R + E)
    (he₀ : evalMatrix t E = 0) (he₁ : jetMatrix t E = 0)
    (hL : Function.Injective (evalMatrix t L).mulVec)
    (hR : Function.Surjective (evalMatrix t R).mulVec)
    (x : J → K) (hx : (evalMatrix t M).mulVec x = 0) :
    ∃ y : J → K, (jetMatrix t M).mulVec x = (evalMatrix t M).mulVec y := by
  have h₀ := congrArg (evalMatrix t) hchart
  rw [evalMatrix_smul,evalMatrix_add,evalMatrix_mul,he₀,add_zero] at h₀
  have h₁ := congrArg (jetMatrix t) hchart
  rw [jetMatrix_smul,jetMatrix_add,jetMatrix_mul,he₁,add_zero] at h₁
  exact kernel_lift_of_two_coefficients _ _ _ _ _ _ _ _ hd h₀ h₁ hL hR x hx

#print axioms kernel_lift_of_vanishing_residual_jet
end RectangularH3.Contact
