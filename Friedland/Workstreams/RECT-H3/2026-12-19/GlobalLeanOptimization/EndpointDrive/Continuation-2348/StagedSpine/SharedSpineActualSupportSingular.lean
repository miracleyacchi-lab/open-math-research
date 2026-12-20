import SharedSpineActualSupportRestrictJet

namespace RectangularH3.SharedSpine.Literal
open Matrix Module LinearMap Polynomial

/-- Constant-chart singular forms in the actual support. -/
def actual_raw_singular_support {a b c : ℕ}
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (x : Fin a → ℂ) (y : Fin b → ℂ) (U : Submodule ℂ (Vel a b)) :
    Submodule ℂ (Dual ℂ (Pair a b)) :=
  LinearMap.range T ⊓ LinearMap.ker (((pairDLinear x y).comp U.subtype).dualMap)

/-- The zero jet term really is the original membership in P_i. This
lets the moving-support derivative feed the existing common-radical
theorem without presuming any additional stationary singularity. -/
theorem actual_support_formJet_eq_zero_of_singular {a b c : ℕ}
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (x : Fin a → ℂ) (y : Fin b → ℂ) (U : Submodule ℂ (Vel a b))
    (G Gdot : Dual ℂ (Pair a b))
    (hG : G ∈ actual_raw_singular_support T x y U) (η ρ : U)
    (hsnd : (formJet G Gdot (pairDerivativeJet x y η.val ρ.val)).snd = 0) :
    formJet G Gdot (pairDerivativeJet x y η.val ρ.val) = 0 := by
  apply Prod.ext
  · have h : (((pairDLinear x y).comp U.subtype).dualMap G) = 0 := hG.2
    have hρ := DFunLike.congr_fun h ρ
    change G (pairD x ρ.val.1 y ρ.val.2) = 0 at hρ
    exact hρ
  · exact hsnd

/-- The starting third vector for a chosen G∈P_i is in the exact
evaluated physical restriction kernel. -/
theorem actual_initial_support_restrict_kernel {I : Type*} {a b c : ℕ}
    (N : RawIndex a b c → ℂ[X]) (x : Fin a → ℂ) (y : Fin b → ℂ)
    (η : Vel a b) (U : Submodule ℂ (Vel a b)) (ρ : I → U)
    (u₀ : Fin c → ℂ)
    (hG : rawNormal (fun I => (N I).coeff 0) u₀ ∈
      actual_raw_singular_support (rawNormal (fun I => (N I).coeff 0)) x y U) :
    (original_support_restrict_rows N x y η (fun i => (ρ i).val)).map
      (Polynomial.evalRingHom 0) *ᵥ u₀ = 0 := by
  classical
  funext i
  have hq := DFunLike.congr_fun (LinearMap.mem_ker.mp hG.2) (ρ i)
  change (rawNormal (fun I => (N I).coeff 0) u₀)
    (pairD x (ρ i).val.1 y (ρ i).val.2) = 0 at hq
  have htest := congrArg (fun t : ℂ[X] => t.eval 0)
    (original_support_restrict_rows_apply N (fun k => Polynomial.C (u₀ k)) x y η
      (fun i => (ρ i).val) i)
  simp only [Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at htest
  change (∑ k, (original_support_restrict_rows N x y η (fun i => (ρ i).val) i k).eval 0 * u₀ k) = 0
  rw [htest,original_support_member_test]
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    pencilValue,Polynomial.eval_X,mul_zero,add_zero,pairD,rawNormal_apply,
    Polynomial.coeff_zero_eq_eval_zero] using hq

#print axioms actual_initial_support_restrict_kernel
#print axioms actual_support_formJet_eq_zero_of_singular
end RectangularH3.SharedSpine.Literal
