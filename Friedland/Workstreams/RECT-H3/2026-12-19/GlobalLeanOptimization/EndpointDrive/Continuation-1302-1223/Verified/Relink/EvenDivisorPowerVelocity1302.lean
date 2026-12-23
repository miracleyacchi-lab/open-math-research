import EvenDivisorQuadraticVelocity1225
import Mathlib.Algebra.Ring.GeomSum
namespace RectangularH3
open scoped BigOperators

noncomputable def evenDivisorCompletedPower1302 {r : ℕ}
    (t : Fin r→ℂ) (i j : Fin r) (n : ℕ) : ℂ :=
  ∑ h ∈ Finset.range n,t i^(n-1-h)*t j^h

/-- Subtract precisely the ordinary diagonal condition. The quotient is the
polynomial completed divided difference for arbitrary power n, using the
same original labels as Eq. (24). -/
theorem even_divisor_power_weight1302 {r : ℕ}
    (t w Y : Fin r→ℂ) (i : Fin r) (n : ℕ) (e : ℂ)
    (ht : ∀ j,j≠i→w j≠0→t j≠t i) :
    (∑ j,evenDivisorDifferenceWeight1225 t w i j*
      (t j^n*e-t i^n*e)*Y j) =
      e*((∑ j,evenDivisorCompletedPower1302 t i j n*w j*Y j)-
        evenDivisorCompletedPower1302 t i i n*w i*Y i) := by
  have hf (j : Fin r) :
      evenDivisorDifferenceWeight1225 t w i j*(t j^n*e-t i^n*e)*Y j =
      e*(evenDivisorCompletedPower1302 t i j n*w j*Y j-
        (if j=i then evenDivisorCompletedPower1302 t i i n*w i*Y i else 0)) := by
    by_cases hji:j=i
    · subst j
      simp [evenDivisorDifferenceWeight1225]
    · by_cases hw:w j=0
      · simp [evenDivisorDifferenceWeight1225,hji,hw]
      · have hn : t j-t i≠0 := sub_ne_zero.mpr (ht j hji hw)
        have hg := geom_sum₂_mul (t j) (t i) n
        have hg' : evenDivisorCompletedPower1302 t i j n*(t j-t i)=t j^n-t i^n := by
          simpa only [evenDivisorCompletedPower1302,mul_comm (t i^_) (t j^_)] using hg
        simp only [evenDivisorDifferenceWeight1225,if_neg hji,sub_zero]
        rw [←sub_mul,←hg']
        field_simp [hn]
  simp_rw [hf]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp

/-- Directly use the original tangent-column relation for the §6.159
partial-partner monomial velocity, rather than treating its free row as a
new independent tangent condition. -/
theorem even_divisor_power_conormal1302 {a b c r : ℕ}
    (t w : Fin r→ℂ) (e1 e2 e : Fin a→ℂ)
    (x : Fin r→Fin a→ℂ) (y : Fin r→Fin b→ℂ)
    (z : Fin r→Fin c→ℂ) (i : Fin r) (n : ℕ)
    (hi : ∀ u,x i u=e1 u+t i*e2 u)
    (hx : ∀ j,w j≠0→∀ u,x j u=e1 u+t j*e2 u)
    (ht : ∀ j,j≠i→w j≠0→t j≠t i)
    (hY : ∀ v,∑ j,w j*y j v=0)
    (lam : ℂ) (hlam : lam≠0)
    (F : (TensorIndex a b c→ℂ) →ₗ[ℂ] ℂ)
    (hOrd : F (fun (u,v,k)=>e u*y i v*z i k)=0)
    (hTan : F ((tangentMatrix (fun j u=>x j u+lam*(t j^n*e u)) y z).mulVec
        (evenDivisorDependency1225 t w e2 y z i))=0) :
    F (fun (u,v,k)=>e u*(∑ j,evenDivisorCompletedPower1302 t i j n*w j*y j v)*z i k)=0 := by
  let T : TensorIndex a b c→ℂ :=
    fun (u,v,k)=>e u*(∑ j,evenDivisorCompletedPower1302 t i j n*w j*y j v)*z i k
  let A : TensorIndex a b c→ℂ := fun (u,v,k)=>e u*y i v*z i k
  have heq : (tangentMatrix (fun j u=>x j u+lam*(t j^n*e u)) y z).mulVec
      (evenDivisorDependency1225 t w e2 y z i) =
      lam • (T-(evenDivisorCompletedPower1302 t i i n*w i) • A) := by
    funext ⟨u,v,k⟩
    rw [even_divisor_literal_first_coefficient1225 t w e1 e2 x
      (fun j u=>t j^n*e u) y z i hi hx ht hY lam u v k]
    rw [even_divisor_power_weight1302 t w (fun j=>y j v) i n (e u) ht]
    dsimp [T,A]
    ring
  change F A=0 at hOrd
  rw [heq,map_smul,map_sub,map_smul,hOrd,smul_zero,sub_zero,smul_eq_mul] at hTan
  exact (mul_eq_zero.mp hTan).resolve_left hlam

#print axioms even_divisor_power_conormal1302
end RectangularH3
