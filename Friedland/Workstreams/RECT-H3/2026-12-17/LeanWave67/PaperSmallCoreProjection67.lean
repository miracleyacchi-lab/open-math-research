import Mathlib.Analysis.Complex.Basic
import PaperSlotInterpolate67
import PaperDominance57
import PaperArcSolve65
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.PaperArc65
set_option maxRecDepth 2048
section
variable {Y I L : Type*} [AddCommGroup Y] [Module ℂ Y]

def weightedCoreD67 (P : Y →ₗ[ℂ] (I → ℂ)) (μ : L → ℂ) : Set (L × I → ℂ) :=
  {z | ∃ v : L → Y, LinearIndependent ℂ v ∧
    z = fun k => μ k.1 * (P (v k.1)) k.2}

theorem weightedCoreD_arcs67 [Fintype L] [DecidableEq L] (P : Y →ₗ[ℂ] (I → ℂ)) (hP : Function.Surjective P)
    (μ : L → ℂ) (hμ : ∀ j, μ j≠0)
    (seed : L → Y) (hseed : LinearIndependent ℂ seed) :
    PaperDominance57.ArcDirections (weightedCoreD67 P μ)
      (fun k => μ k.1 * (P (seed k.1)) k.2) := by
  classical
  intro u
  obtain ⟨T,hT⟩ := RectangularH3.Paper.interpolate_independent hseed
    (fun j : L => Pi.single j (1 : ℂ))
  choose w hw using fun j : L => hP ((μ j)⁻¹ • (fun k : I => u (j,k)))
  have hdir (j : L) (k : I) : μ j * (P (w j)) k=u (j,k) := by
    rw [hw j]
    change μ j*((μ j)⁻¹*u (j,k))=_
    rw [← mul_assoc,mul_inv_cancel₀ (hμ j),one_mul]
  let v : ℂ → L → Y := fun t j => seed j+t • w j
  let M : Matrix (L) (L) ℂ[X] := fun j k =>
    Polynomial.C (T (seed j) k)+Polynomial.X*Polynomial.C (T (w j) k)
  have hmat (t : ℂ) : evalM t M=
      Matrix.of (fun j k => T (v t j) k) := by
    ext j k
    change (M j k).eval t=T (v t j) k
    simp [M,v,Pi.smul_apply,smul_eq_mul]
    ring
  have h0 : M.det.eval 0=1 := by
    rw [← eval_det M 0,hmat 0]
    have he : Matrix.of (fun j k => T (v 0 j) k)=(1 : Matrix (L) (L) ℂ) := by
      ext j k
      change T (v 0 j) k=(1 : Matrix (L) (L) ℂ) j k
      rw [show v 0 j=seed j by simp [v],hT j]
      by_cases hjk : j=k
      · subst k
        simp
      · rw [Matrix.one_apply_ne hjk]
        simp [Ne.symm hjk]
    rw [he,Matrix.det_one]
  have hind (t : ℂ) (ht : M.det.eval t≠0) : LinearIndependent ℂ (v t) := by
    have hu : IsUnit (evalM t M) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.mpr (fun he => ht ((eval_det M t).symm.trans he)))
    have hi := Matrix.linearIndependent_rows_iff_isUnit.2 hu
    apply LinearIndependent.of_comp T
    rw [hmat t] at hi
    exact hi
  refine ⟨fun k => M.det*Polynomial.C (u k),M.det,h0,?_,?_⟩
  · intro k
    rw [Polynomial.eval_mul,h0,Polynomial.eval_C,one_mul]
  · intro t ht
    refine ⟨v t,hind t ht,?_⟩
    funext k
    rw [Polynomial.eval_mul,Polynomial.eval_C,← mul_assoc,div_mul_cancel₀ _ ht]
    simp only [v,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_add,mul_left_comm (μ k.1) t,hdir k.1 k.2]
    exact add_comm _ _

theorem weightedCoreD_dominant67 [Fintype L] [DecidableEq L] (P : Y →ₗ[ℂ] (I → ℂ)) (hP : Function.Surjective P)
    (μ : L → ℂ) (hμ : ∀ j, μ j≠0) (seed : L → Y)
    (hseed : LinearIndependent ℂ seed) (f : MvPolynomial (L × I) ℂ) (hf : f≠0) :
    ∃ z ∈ weightedCoreD67 P μ, MvPolynomial.eval z f≠0 :=
  PaperDominance57.separates (weightedCoreD_arcs67 P hP μ hμ seed hseed) f hf
end

theorem coreCoordinateSeed67 {b₀ : ℕ} (hb : 20≤b₀) :
    LinearIndependent ℂ (fun (j : Fin 20) => (Pi.single (Fin.castLE hb j) (1 : ℂ) : Fin b₀ → ℂ)) :=
  (Pi.linearIndependent_single_one (Fin b₀) ℂ).comp _ (Fin.castLE_injective hb)

#print axioms weightedCoreD_arcs67
#print axioms weightedCoreD_dominant67
#print axioms coreCoordinateSeed67
end RectangularH3.Paper.SmallSeam
