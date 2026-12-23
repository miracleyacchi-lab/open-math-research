import EvenDivisorFirstCoefficient1225
namespace RectangularH3
open scoped BigOperators

/-- The common quadratic velocity t_j^2 e used in V24 §6.157.
The contribution at j=i is exactly an ordinary-axis column. -/
theorem even_divisor_quadratic_weight1225 {r : ℕ}
    (t w Y : Fin r → ℂ) (i : Fin r) (e : ℂ)
    (ht : ∀ j, j≠i → w j≠0 → t j≠t i)
    (hY : ∑ j, w j*Y j=0) :
    (∑ j, evenDivisorDifferenceWeight1225 t w i j *
      (t j^2*e-t i^2*e)*Y j) =
    e*((∑ j, w j*t j*Y j)-2*t i*w i*Y i) := by
  have hf (j : Fin r) :
      evenDivisorDifferenceWeight1225 t w i j *
        (t j^2*e-t i^2*e)*Y j =
      e*(w j*t j*Y j+t i*(w j*Y j)-
        (if j=i then 2*t i*w i*Y i else 0)) := by
    by_cases hji : j=i
    · subst j
      simp only [evenDivisorDifferenceWeight1225, ite_true]
      ring
    · by_cases hw : w j=0
      · simp [evenDivisorDifferenceWeight1225,hji,hw]
      · have hn : t j-t i≠0 := sub_ne_zero.mpr (ht j hji hw)
        simp only [evenDivisorDifferenceWeight1225,if_neg hji,sub_zero]
        field_simp [hn]
        ring
  rw [show (∑ j, evenDivisorDifferenceWeight1225 t w i j *
       (t j^2*e-t i^2*e)*Y j)=
       ∑ j, e*(w j*t j*Y j+t i*(w j*Y j)-
        (if j=i then 2*t i*w i*Y i else 0)) from
          Finset.sum_congr rfl (fun j _=>hf j)]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hY]
  simp

/-- With the original ordinary column annihilated, the actual deformed
tangent equation implies the paper's P1 Y diag(t) w equation (represented
in the original tensor coordinates). No new free receiver variable. -/
theorem even_divisor_quadratic_conormal1225 {a b c r : ℕ}
    (t w : Fin r → ℂ) (e1 e2 e : Fin a → ℂ)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (i : Fin r)
    (hi : ∀ u, x i u=e1 u+t i*e2 u)
    (hx : ∀ j, w j≠0 → ∀ u, x j u=e1 u+t j*e2 u)
    (ht : ∀ j, j≠i → w j≠0 → t j≠t i)
    (hY : ∀ v, ∑ j, w j*y j v=0)
    (lam : ℂ) (hlam : lam≠0)
    (F : (TensorIndex a b c → ℂ) →ₗ[ℂ] ℂ)
    (hOrd : F (fun (u,v,k)=>e u*y i v*z i k)=0)
    (hTan : F ((tangentMatrix (fun j u=>x j u+lam*(t j^2*e u)) y z).mulVec
        (evenDivisorDependency1225 t w e2 y z i))=0) :
    F (fun (u,v,k)=>e u*(∑ j,w j*t j*y j v)*z i k)=0 := by
  let T : TensorIndex a b c → ℂ := fun (u,v,k)=>e u*(∑ j,w j*t j*y j v)*z i k
  let A : TensorIndex a b c → ℂ := fun (u,v,k)=>e u*y i v*z i k
  have heq : (tangentMatrix (fun j u=>x j u+lam*(t j^2*e u)) y z).mulVec
        (evenDivisorDependency1225 t w e2 y z i) =
        lam • (T-(2*t i*w i) • A) := by
    funext ⟨u,v,k⟩
    rw [even_divisor_literal_first_coefficient1225 t w e1 e2 x
      (fun j u=>t j^2*e u) y z i hi hx ht hY lam u v k]
    rw [even_divisor_quadratic_weight1225 t w (fun j=>y j v) i (e u) ht (hY v)]
    dsimp [T,A]
    ring
  change F A=0 at hOrd
  rw [heq,map_smul,map_sub,map_smul,hOrd,smul_zero,sub_zero,smul_eq_mul] at hTan
  exact (mul_eq_zero.mp hTan).resolve_left hlam

#print axioms even_divisor_quadratic_weight1225
#print axioms even_divisor_quadratic_conormal1225
end RectangularH3
