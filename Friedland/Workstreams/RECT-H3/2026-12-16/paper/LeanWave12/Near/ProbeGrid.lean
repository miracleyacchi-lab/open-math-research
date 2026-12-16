import ExactVelocity
import ProjectedTangent
import ContactColumns

/-! The three-arm multilinear annihilator test is exactly the checked
grid target. Unlike a rank surrogate, it quantifies the literal probes. -/
namespace RectangularH3.OneSided
open scoped BigOperators Matrix
noncomputable section
set_option linter.unusedSimpArgs false

variable {a b c r : ℕ}

abbrev Cube (a b c : ℕ) :=
  Probes ℂ (Fin a → ℂ) (Fin b → ℂ) (Fin c → ℂ)

def probeOf (f : TensorIndex a b c → ℂ) : Cube a b c :=
  ∑ i : Fin a, (LinearMap.proj i).smulRight
    (∑ j : Fin b, (LinearMap.proj j).smulRight
      (∑ k : Fin c, f (i,j,k) • (LinearMap.proj k : (Fin c → ℂ) →ₗ[ℂ] ℂ)))

def axis (p : Fin a) : Fin a → ℂ := fun q => if q=p then 1 else 0

theorem probe_expansion (f : TensorIndex a b c → ℂ)
    (x : Fin a → ℂ) (y : Fin b → ℂ) (z : Fin c → ℂ) :
    probeOf f x y z = ∑ i, x i * ∑ j, y j * ∑ k, f (i,j,k) * z k := by
  simp [probeOf,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

private theorem axis_expands (v : Fin a → ℂ) : v = ∑ p, v p • axis p := by
  classical
  funext q
  simp [axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,Finset.sum_ite_eq]

theorem probeOf_coordinate (f : TensorIndex a b c → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
    probeOf f (axis i) (axis j) (axis k) = f (i,j,k) := by
  classical
  simp [probe_expansion,axis,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem probeOf_annihilates
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (f : TensorIndex a b c → ℂ) (h : (tangentMatrix x y z)ᵀ.mulVec f = 0) :
    Annihilates (probeOf f) x y z := by
  classical
  have H₁ (p : Fin r) (i : Fin a) : probeOf f (axis i) (y p) (z p) = 0 := by
    have h' := congrFun h (p,.inl i)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.transpose_apply,
      tangentMatrix,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Pi.zero_apply] at h'
    rw [probe_expansion]
    simp only [axis,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simpa only [Finset.mul_sum] using
      (Eq.trans (Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => show y p j * (f (i,j,k) * z p k) =
          (y p j * z p k) * f (i,j,k) by ring))) h')
  have H₂ (p : Fin r) (j : Fin b) : probeOf f (x p) (axis j) (z p) = 0 := by
    have h' := congrFun h (p,.inr (.inl j))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.transpose_apply,
      tangentMatrix,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Pi.zero_apply] at h'
    rw [probe_expansion]
    simp only [axis,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simpa only [Finset.mul_sum] using
      (Eq.trans (Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun k _ => show x p i * (f (i,j,k) * z p k) =
          (x p i * z p k) * f (i,j,k) by ring))) h')
  have H₃ (p : Fin r) (k : Fin c) : probeOf f (x p) (y p) (axis k) = 0 := by
    have h' := congrFun h (p,.inr (.inr k))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.transpose_apply,
      tangentMatrix,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Pi.zero_apply] at h'
    rw [probe_expansion]
    simp only [axis,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simpa only [Finset.mul_sum,mul_assoc] using h'
  constructor
  · intro p v
    rw [axis_expands v]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,H₁,
      smul_zero,Finset.sum_const_zero]
  · intro p v
    rw [axis_expands v]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,H₂,
      smul_zero,Finset.sum_const_zero]
  · intro p v
    rw [axis_expands v]
    simp only [map_sum,map_smul,H₃,smul_zero,Finset.sum_const_zero]

theorem probe_grid
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (h : ∀ F : Cube a b c, Annihilates F x y z → F = 0) :
    GridSpan a b c r := by
  apply grid_of_complex
  apply complexSpan_of_tangent_matrix x y z
  apply (Contact.mulVec_injective_iff_transpose_surjective (tangentMatrix x y z)ᵀ).mp
  intro u v huv
  have hker : (tangentMatrix x y z)ᵀ.mulVec (u-v) = 0 := by
    rw [Matrix.mulVec_sub,huv,sub_self]
  have hu := h _ (probeOf_annihilates x y z (u-v) hker)
  apply sub_eq_zero.mp
  funext ⟨i,j,k⟩
  rw [← probeOf_coordinate (u-v) i j k,hu]
  rfl

#print axioms probe_grid
end
end RectangularH3.OneSided
