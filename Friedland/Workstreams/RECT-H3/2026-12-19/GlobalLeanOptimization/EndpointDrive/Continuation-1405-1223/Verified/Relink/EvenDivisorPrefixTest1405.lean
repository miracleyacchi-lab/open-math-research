import FourIntervalCoefficients1338
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace RectangularH3.Four.V24
open Matrix Polynomial Equiv
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The original single flat coordinate system, including untouched
coordinates after the last complete interval. -/
def flatColumns1405 (k l : ℕ) (X : Fin (k*l)→ℂ) (r:ℕ) (x:Fin l) : ℂ :=
  if h:r*l+x.val<k*l then X ⟨r*l+x.val,h⟩ else 0

def prefixTest1405 (k l m J : ℕ) (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) :
    (Fin (k*l)→ℂ) →ₗ[ℂ] (Fin J×Fin m→ℂ) where
  toFun X iu := ∑ x:Fin l, ζ iu.2 x *
    (∑ j:Fin (intervalWidth1338 l (iu.1.val*m) ((iu.1.val+1)*m)),
      flatColumns1405 k l X ((iu.1.val*m)/l+j.val) x * t iu.2^j.val)
  map_add' X Y := by
    ext ⟨i,u⟩
    change (∑ x:Fin l, ζ u x * (∑ j:Fin (intervalWidth1338 l (i.val*m) ((i.val+1)*m)),
      flatColumns1405 k l (X+Y) ((i.val*m)/l+j.val) x * t u^j.val))=_
    have hf (r:ℕ) (x:Fin l) : flatColumns1405 k l (X+Y) r x =
        flatColumns1405 k l X r x+flatColumns1405 k l Y r x := by
      unfold flatColumns1405
      split_ifs <;> simp
    simp only [hf,add_mul,Finset.sum_add_distrib,mul_add,Pi.add_apply]
  map_smul' c X := by
    ext ⟨i,u⟩
    change (∑ x:Fin l,ζ u x * (∑ j:Fin (intervalWidth1338 l (i.val*m) ((i.val+1)*m)),
      flatColumns1405 k l (c • X) ((i.val*m)/l+j.val) x * t u^j.val))=_
    have hf (r:ℕ) (x:Fin l) : flatColumns1405 k l (c • X) r x =
        c*flatColumns1405 k l X r x := by
      unfold flatColumns1405
      split_ifs <;> simp
    simp only [hf,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_assoc,←Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [RingHom.id_apply]
    ac_rfl

/-- The linear test is exactly the actual interval polynomial, not
a separately chosen row coefficient. -/
theorem prefix_test_readback1405 {k l m J : ℕ}
    (t:Fin m→ℂ) (ζ:Fin m→Fin l→ℂ) (X:Fin (k*l)→ℂ)
    (i:Fin J) (u:Fin m) :
    prefixTest1405 k l m J t ζ X (i,u)=
      dotProduct (ζ u)
        (fun x=>(intervalPoly1338 (flatColumns1405 k l X) (i.val*m/l)
          (intervalWidth1338 l (i.val*m) ((i.val+1)*m)) x).eval (t u)) := by
  simp only [prefixTest1405, LinearMap.coe_mk, AddHom.coe_mk,intervalPoly1338,dotProduct,
    Polynomial.eval_finsetSum,Polynomial.eval_monomial]

#print axioms prefixTest1405
#print axioms prefix_test_readback1405
end
end RectangularH3.Four.V24
