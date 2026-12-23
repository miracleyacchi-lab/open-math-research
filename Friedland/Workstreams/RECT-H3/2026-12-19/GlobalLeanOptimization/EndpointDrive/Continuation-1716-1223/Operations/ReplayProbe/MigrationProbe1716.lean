import EvenDivisorMixedPhysical1630
namespace RectangularH3.EvenDivisor
open scoped BigOperators
theorem migrationProbe1716 {a b c r q : ℕ}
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
      eps*F (fun (u,v,k)=>e u*(∑ j,evenDivisorCompletedPower1302 t i j n*w j*y j v)*z i k)=0 :=
  mixed_power_physical1630 t w e1 e2 e E x y z i n eps lam hlam hi hx ht hY F hOrd hOrdE hTan
end RectangularH3.EvenDivisor
