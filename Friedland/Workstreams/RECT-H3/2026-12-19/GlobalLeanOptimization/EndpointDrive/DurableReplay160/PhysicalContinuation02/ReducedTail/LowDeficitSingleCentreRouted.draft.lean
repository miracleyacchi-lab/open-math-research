import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
namespace RectangularH3.LowDeficit.SingleCentreTwo
theorem actual_single_centre_routed_mem {A B C : Type*}
    (V : Submodule ℂ (A → B → C → ℂ))
    (x vi vj : A → ℂ) (y : B → ℂ) (z : C → ℂ)
    (t : ℂ) (ht : t≠0)
    (hC : (fun i j k => (x i+t*vj i)*(y j*z k)) ∈ V)
    (hB : (fun i j k => (x i+t*vi i)*(y j*z k)) ∈ V) :
    (fun i j k => (vj i-vi i)*(y j*z k)) ∈ V := by
  have hd := V.smul_mem t⁻¹ (V.sub_mem hC hB)
  convert hd using 1
  funext i j k
  change (vj i - vi i) * (y j * z k) =
    t⁻¹ * ((x i+t*vj i)*(y j*z k)-(x i+t*vi i)*(y j*z k))
  rw [show (x i+t*vj i)*(y j*z k)-(x i+t*vi i)*(y j*z k) =
      t*((vj i-vi i)*(y j*z k)) by ring,
    ← mul_assoc (t⁻¹) t _,inv_mul_cancel₀ ht,one_mul]
#print axioms actual_single_centre_routed_mem
end RectangularH3.LowDeficit.SingleCentreTwo
