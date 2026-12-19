import CoreFanPhysicalDerivDescend457
import Mathlib.FieldTheory.Separable

namespace RectangularH3.FortyEight.SmallWide
open Polynomial
noncomputable section

/-- Solve the minimal-polynomial relation and descend to the simple
extension. The coefficient derivative d₀ is evaluated at z but keeps
the polynomial variable constant. -/
theorem physical_simple_deriv_extension458 {C K L : Type*}
    [Field C] [Field K] [Field L] [CharZero K]
    [Algebra C K] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
    (z : L) (hz : IsIntegral K z)
    (hs : Function.Surjective (aeval z : K[X] →ₐ[K] L))
    (d₀ : K[X] →ₗ[C] L) (h1 : d₀ 1=0)
    (hp : ∀ p q, d₀ (p*q) = aeval z p*d₀ q+aeval z q*d₀ p) :
    ∃ d : Derivation C L L, ∀ a : K, d (algebraMap K L a) = d₀ (Polynomial.C a) := by
  let f : K[X] →ₐ[C] L := (aeval z : K[X] →ₐ[K] L).restrictScalars C
  let t := -(d₀ (minpoly K z)) / aeval z (derivative (minpoly K z))
  let q : K[X] →ₗ[C] L := ((aeval z).toLinearMap.comp derivative).restrictScalars C
  let d := d₀+t • q
  have hn : aeval z (derivative (minpoly K z)) ≠ 0 :=
    (minpoly.irreducible hz).separable.aeval_derivative_ne_zero (minpoly.aeval K z)
  have hq (p : K[X]) : q p = aeval z (derivative p) := rfl
  have hd (p : K[X]) : d p = d₀ p+t * aeval z (derivative p) := by
    simp [d,hq,smul_eq_mul]
  have hmul (p q : K[X]) : d (p*q) = f p*d q+f q*d p := by
    simp only [hd,hp,derivative_mul,map_add,map_mul]
    change _ = aeval z p * (d₀ q + t * aeval z (derivative q)) +
      aeval z q * (d₀ p + t * aeval z (derivative p))
    ring
  have hmin : d (minpoly K z)=0 := by
    rw [hd]
    dsimp [t]
    field_simp [hn]
    ring
  have hker (p : K[X]) (h : f p=0) : d p=0 := by
    obtain ⟨q,rfl⟩ := minpoly.dvd K z h
    rw [hmul,hmin]
    change aeval z (minpoly K z) * d q + f q * 0 = 0
    rw [minpoly.aeval,zero_mul,mul_zero,zero_add]
  obtain ⟨e,he⟩ := physical_deriv_descends457 f hs d (by simp [hd,h1]) hmul hker
  refine ⟨e,fun a => ?_⟩
  have h := he (Polynomial.C a)
  simpa [f,hd] using h

#print axioms physical_simple_deriv_extension458
end
end RectangularH3.FortyEight.SmallWide
