import NodalGeneric
import ProjectedTangent

/-!
# Genuine shared tangent lift from a dual annihilator computation

Any covector killing all the literal tangent columns gives one bilinear
form for each label, by contraction along its third factor. These forms
annihilate all marked products and the two arms of that label.
-/
namespace RectangularH3.Nodal
noncomputable section
open scoped Matrix

variable {a b c r : ℕ}

abbrev Dual (a b c : ℕ) := Fin c → Fin b → Fin a → ℂ

def mix (u : Fin c → ℂ) (F : Dual a b c) : Fin b → Fin a → ℂ :=
  fun j i => ∑ k, u k * F k j i

theorem dual_equations (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (f : TensorIndex a b c → ℂ)
    (hf : (tangentMatrix x y z)ᵀ.mulVec f = 0) (p : Fin r) :
    Ann x y p (mix (z p) (fun k j i => f (i,j,k))) := by
  have hrad (q : Fin r) (k : Fin c) :
      ∑ j, y q j * ∑ i, x q i * f (i,j,k) = 0 := by
    have h := congrFun hf (q,.inr (.inr k))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, Matrix.transpose_apply,
      tangentMatrix,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.zero_apply] at h
    rw [Finset.sum_comm] at h
    simp_rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  refine ⟨?_,?_,?_⟩
  · intro q
    simp only [mix,Finset.mul_sum]
    simp_rw [show ∀ j i k, y q j * (x q i * (z p k * f (i,j,k))) =
      z p k * (y q j * (x q i * f (i,j,k))) from fun _ _ _ => by ring]
    calc
      _ = ∑ j, ∑ k, ∑ i, z p k * (y q j * (x q i * f (i,j,k))) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,hrad,mul_zero,Finset.sum_const_zero]
  · intro i
    have h := congrFun hf (p,.inl i)
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type, tangentMatrix,
      ite_mul,Finset.sum_ite_eq] at h
    simpa only [mix,Finset.mul_sum,mul_assoc] using h
  · intro j
    have h := congrFun hf (p,.inr (.inl j))
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,tangentMatrix,
      ite_mul,Finset.sum_ite_eq] at h
    simpa only [mix,Finset.mul_sum,mul_assoc] using h

theorem span_of_dual (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ)
    (h : ∀ F : Dual a b c, (∀ p, Ann x y p (mix (z p) F)) → F = 0) :
    ComplexSpan a b c r := by
  apply complexSpan_of_tangent_matrix x y z
  apply (Contact.mulVec_injective_iff_transpose_surjective (tangentMatrix x y z)ᵀ).mp
  intro u v huv
  have he : (tangentMatrix x y z)ᵀ.mulVec (u-v) = 0 := by
    rw [Matrix.mulVec_sub,huv,sub_self]
  have hz := h _ (dual_equations x y z _ he)
  apply sub_eq_zero.mp
  funext ⟨i,j,k⟩
  exact congrFun (congrFun (congrFun hz k) j) i

end
#print axioms span_of_dual
end RectangularH3.Nodal
