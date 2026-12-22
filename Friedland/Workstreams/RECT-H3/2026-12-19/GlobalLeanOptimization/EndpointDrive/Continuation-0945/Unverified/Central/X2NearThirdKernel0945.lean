import X2NearZeroKernel0945
import X2QuarticChainSystem0245

namespace RectangularH3.X2
open scoped Matrix BigOperators
variable {k I J H E : Type*} [Field k] [Fintype I] [Fintype J]
variable [AddCommGroup E] [Module k E]

/-- The contraction through the same actual third vectors at every second
coordinate. It lands in ker N when the original third evaluation does;
no choice of a new third table is needed. -/
def nearThirdContract0945 (z : H → J → k) (u : I × J → k)
    (w : I → k) : H → k :=
  fun h => ∑ ij : I × J, (w ij.1 * z h ij.2) * u ij

def nearDiag0945 (a : H → k) : (H → k) →ₗ[k] (H → k) where
  toFun x h := a h * x h
  map_add' _ _ := by funext h; exact mul_add _ _ _
  map_smul' _ _ := by funext h; exact mul_left_comm _ _ _

/-- From the exact normalized matrix, obtain the original recurrence
and membership in the same physical third kernel. The next step is
the interval split and physical moment chart for these actual vectors. -/
theorem near_zero_receiver_recurrence0945
    {d : ℕ} (linked : ℕ → Bool) (x link : ℕ → I → k) (xEnd : I → k)
    (τ lam : H → k) (hτ : ∀ h, τ h ≠ 0) (hlam : ∀ h, lam h ≠ 0)
    (z : H → J → k) (N : (H → k) →ₗ[k] E)
    (hN : ∀ j : J, N (fun h => z h j) = 0)
    (u : I × J → k)
    (hu : (nearZeroOwnerReceiver0945 (d:=d) linked x link xEnd τ lam z).transpose.mulVec u = 0) :
    let X := nearThirdContract0945 z u ∘ x
    let W := nearThirdContract0945 z u ∘ link
    let F := nearThirdContract0945 z u xEnd
    let D := nearDiag0945 lam
    let T := nearDiag0945 (fun h => (τ h)⁻¹)
    (∀ j, N (X j) = 0) ∧ (∀ j, N (W j) = 0) ∧ N F = 0 ∧
    (∀ j : Fin d, X (j.val+1) = D (if linked j.val then W j.val + T (X j.val) else X j.val)) ∧
    F = -T (X d) := by
  classical
  intro X W F D T
  have hU (v : I → k) : N (nearThirdContract0945 z u v) = 0 := by
    have he : nearThirdContract0945 z u v =
        ∑ ij : I × J, (v ij.1 * u ij) • (fun h => z h ij.2) := by
      funext h
      simp only [nearThirdContract0945, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    rw [he, map_sum]
    simp [hN]
  obtain ⟨ho,hd⟩ := (near_zero_receiver_kernel_iff0945 linked x link xEnd τ lam z u).mp hu
  refine ⟨fun j => hU (x j),fun j => hU (link j),hU xEnd,?_,?_⟩
  · intro j
    funext h
    have he := hd j h
    change -(lam h)⁻¹ * X (j.val+1) h +
      (if linked j.val then W j.val h + X j.val h / τ h else X j.val h) = 0 at he
    have hmul (c w : k) (hZ : -(lam h)⁻¹ * c + w = 0) : c = lam h * w := by
      have hh := congrArg (fun t : k => lam h * t) hZ
      change lam h * (-(lam h)⁻¹ * c + w) = lam h * 0 at hh
      rw [mul_add,mul_zero,← mul_assoc,mul_neg,mul_inv_cancel₀ (hlam h),neg_mul,one_mul] at hh
      rw [neg_add_eq_sub] at hh
      exact (sub_eq_zero.mp hh).symm
    cases hlink : linked j.val
    · simp only [hlink,Bool.false_eq_true,if_false] at he
      simpa only [D,T,nearDiag0945,LinearMap.coe_mk,AddHom.coe_mk,hlink,Bool.false_eq_true,if_false]
        using hmul _ _ he
    · simp only [hlink,if_true,div_eq_mul_inv,mul_comm (X j.val h) ((τ h)⁻¹)] at he
      simpa only [D,T,nearDiag0945,LinearMap.coe_mk,AddHom.coe_mk,hlink,if_true,Pi.add_apply]
        using hmul _ _ he
  · funext h
    have he := ho h
    change X d h + τ h * F h = 0 at he
    change F h = -((τ h)⁻¹ * X d h)
    have he' := eq_neg_of_add_eq_zero_right he
    calc
      F h = (τ h)⁻¹ * (τ h * F h) := by rw [← mul_assoc, inv_mul_cancel₀ (hτ h), one_mul]
      _ = -((τ h)⁻¹ * X d h) := by rw [he', mul_neg]

#print axioms near_zero_receiver_recurrence0945
end RectangularH3.X2
