import EvenDivisorPowerVelocity1302
namespace RectangularH3.EvenDivisor
open scoped BigOperators
noncomputable section
/-- The physical divided-difference equation for the *single* source
kernel vector and the same mixed prior/target velocity. The ordinary
conormal terms cancel before the quotient readback. -/
theorem mixed_power_physical1630 {a b c r q : ℕ}
    (t w : Fin r → ℂ) (e1 e2 e : Fin a → ℂ) (E : Fin q → Fin a → ℂ)
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (i : Fin r) (n : ℕ) (eps lam : ℂ) (hlam : lam ≠ 0)
    (hi : ∀ u, x i u=e1 u+t i*e2 u)
    (hx : ∀ j, w j≠0 → ∀ u, x j u=e1 u+t j*e2 u)
    (ht : ∀ j, j≠i → w j≠0 → t j≠t i)
    (hY : ∀ v, ∑ j, w j*y j v=0)
    (F : (TensorIndex a b c → ℂ) →ₗ[ℂ] ℂ)
    (hOrd : ∀ g, F (fun (u,v,k)=>E g u*y i v*z i k)=0)
    (hOrdE : F (fun (u,v,k)=>e u*y i v*z i k)=0)
    (hTan : F ((tangentMatrix (fun j u=>x j u+lam*((∑ g,E g u*t j^2)+eps*e u*t j^n)) y z).mulVec
      (evenDivisorDependency1225 t w e2 y z i))=0) :
    (∑ g, F (fun (u,v,k)=>E g u*(∑ j,t j*w j*y j v)*z i k)) +
      eps*F (fun (u,v,k)=>e u*(∑ j,evenDivisorCompletedPower1302 t i j n*w j*y j v)*z i k)=0 := by
  classical
  let A (g : Fin q) : TensorIndex a b c → ℂ := fun (u,v,k)=>E g u*(∑ j,t j*w j*y j v)*z i k
  let B : TensorIndex a b c → ℂ := fun (u,v,k)=>e u*(∑ j,evenDivisorCompletedPower1302 t i j n*w j*y j v)*z i k
  let D (g : Fin q) : TensorIndex a b c → ℂ := fun (u,v,k)=>E g u*y i v*z i k
  let T : TensorIndex a b c → ℂ := fun (u,v,k)=>e u*y i v*z i k
  let p : Fin r → Fin a → ℂ := fun j u=>(∑ g,E g u*t j^2)+eps*e u*t j^n
  have hp : (tangentMatrix (fun j u=>x j u+lam*p j u) y z).mulVec
    (evenDivisorDependency1225 t w e2 y z i) = lam •
    ((∑ g, (A g-(evenDivisorCompletedPower1302 t i i 2*w i) • D g)) + eps •
       (B-(evenDivisorCompletedPower1302 t i i n*w i) • T)) := by
    funext ⟨u,v,k⟩
    rw [even_divisor_literal_first_coefficient1225 t w e1 e2 x p y z i hi hx ht hY lam u v k]
    have hsplit : (∑ j,evenDivisorDifferenceWeight1225 t w i j * (p j u-p i u)*y j v) =
        (∑ g,∑ j,evenDivisorDifferenceWeight1225 t w i j*(t j^2*E g u-t i^2*E g u)*y j v) +
        eps*(∑ j,evenDivisorDifferenceWeight1225 t w i j*(t j^n*e u-t i^n*e u)*y j v) := by
      calc
        _ = ∑ j, ((∑ g,evenDivisorDifferenceWeight1225 t w i j*(t j^2*E g u-t i^2*E g u)*y j v) +
          eps*(evenDivisorDifferenceWeight1225 t w i j*(t j^n*e u-t i^n*e u)*y j v)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hsum : (∑ g,evenDivisorDifferenceWeight1225 t w i j*(t j^2*E g u-t i^2*E g u)*y j v) =
            evenDivisorDifferenceWeight1225 t w i j*((∑ g,t j^2*E g u)-(∑ g,t i^2*E g u))*y j v := by
            rw [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_sub_distrib]
          have hswap (j : Fin r) : (∑ g,t j^2*E g u)=(∑ g,E g u*t j^2) := by
            apply Finset.sum_congr rfl; intro g _; ring
          rw [hsum,hswap j,hswap i]
          dsimp [p]
          ring
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_comm]
    rw [hsplit]
    simp_rw [even_divisor_power_weight1302 t w (fun j=>y j v) i 2 _ ht]
    rw [even_divisor_power_weight1302 t w (fun j=>y j v) i n _ ht]
    have hcomp : (∑ j,evenDivisorCompletedPower1302 t i j 2*w j*y j v) = ∑ j,t j*w j*y j v := by
      simp only [evenDivisorCompletedPower1302,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSubDiff,pow_zero,pow_one,zero_add,one_mul,mul_one]
      simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,hY v,mul_zero,zero_add]
    simp only [hcomp]
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul,A,B,D,T]
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
    ring
  change F ((tangentMatrix (fun j u=>x j u+lam*p j u) y z).mulVec (evenDivisorDependency1225 t w e2 y z i))=0 at hTan
  rw [hp,map_smul,map_add,map_sum,map_smul,map_sub,map_smul] at hTan
  have hd : ∀ g,F (D g)=0 := hOrd
  have ht' : F T=0 := hOrdE
  simp only [map_sub,map_smul,hd,ht',smul_eq_mul,mul_zero,sub_zero] at hTan
  exact (mul_eq_zero.mp hTan).resolve_left hlam
#print axioms mixed_power_physical1630
end
end RectangularH3.EvenDivisor
