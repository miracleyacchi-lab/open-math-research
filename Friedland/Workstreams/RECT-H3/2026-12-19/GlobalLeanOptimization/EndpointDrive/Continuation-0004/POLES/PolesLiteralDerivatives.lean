import PolesLiteralHitPlacement2329
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.FiveCorePoles
open Matrix
open scoped BigOperators
variable {K : Type*} [Field K]

/-- Original source first-coordinate factors: four ordinary normalized
vectors in one source column, with one DH update on its own pair. -/
def poles_source_coord (ell : Fin 6 → K) (d : Fin 3 → Fin 2 → K)
    (t : Fin 3) (i : Fin 3 × Fin 2) : K :=
  ell (polesBankCoord2329 i.1 i.2) + if t=i.1 then d i.1 i.2 else 0

/-- Row-derivative evaluation at the seventh physical coordinate. -/
def poles_row_seventh (e β0 : (Fin 3 → K) →ₗ[K] K)
    (β : Fin 3 → (Fin 3 → K) →ₗ[K] K) :
    (Fin 3 → K) →ₗ[K] K := β0 + (∑ t, β t) + e

/-- The other six literal row derivatives from (2): all four source
factors and the single shared source extra, paired with F_v e_i. -/
def poles_row_first_six (ell b : Fin 6 → K) (d : Fin 3 → Fin 2 → K)
    (β0 e : (Fin 3 → K) →ₗ[K] K) (β : Fin 3 → (Fin 3 → K) →ₗ[K] K)
    (t : Fin 3) (i : Fin 2) : K :=
  let f : Fin 3 → K := polesPlaneFrame t i
  ell (polesBankCoord2329 t i) * β0 f +
    (∑ a : Fin 3, poles_source_coord ell d a (t,i) * β a f) +
    b (polesBankCoord2329 t i) * e f

theorem poles_row_first_six_reduction (ell b : Fin 6 → K) (d : Fin 3 → Fin 2 → K)
    (β0 e : (Fin 3 → K) →ₗ[K] K) (β : Fin 3 → (Fin 3 → K) →ₗ[K] K)
    (h7 : poles_row_seventh e β0 β = 0)
    (t : Fin 3) (i : Fin 2) (h : poles_row_first_six ell b d β0 e β t i = 0) :
    let f : Fin 3 → K := polesPlaneFrame t i
    d t i * β t f = -( (b (polesBankCoord2329 t i) -
      ell (polesBankCoord2329 t i)) * e f) := by
  let f : Fin 3 → K := polesPlaneFrame t i
  have hs := DFunLike.congr_fun h7 f
  simp only [poles_row_seventh,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.zero_apply] at hs
  have hh : poles_row_first_six ell b d β0 e β t i =
    ell (polesBankCoord2329 t i) * (β0 f + ∑ a, β a f) +
      d t i * β t f + b (polesBankCoord2329 t i) * e f := by
    unfold poles_row_first_six poles_source_coord
    simp only [add_mul, Finset.sum_add_distrib, ←Finset.mul_sum, ite_mul, zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    ring
  rw [hh] at h
  change d t i * β t f = -((b (polesBankCoord2329 t i) -
      ell (polesBankCoord2329 t i)) * e f)
  linear_combination h - ell (polesBankCoord2329 t i) * hs

theorem poles_beta_zero_readback
    (β0 e : (Fin 3 → K) →ₗ[K] K) (β : Fin 3 → (Fin 3 → K) →ₗ[K] K)
    (h7 : poles_row_seventh e β0 β = 0) (hβ : ∀ t, β t = 0) (he : e = 0) :
    β0 = 0 := by
  simpa [poles_row_seventh,hβ,he] using h7

#print axioms poles_row_first_six_reduction
#print axioms poles_beta_zero_readback
end RectangularH3.FiveCorePoles
