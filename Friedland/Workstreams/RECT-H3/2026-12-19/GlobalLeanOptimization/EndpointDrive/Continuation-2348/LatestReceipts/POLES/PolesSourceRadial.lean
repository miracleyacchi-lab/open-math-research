import PolesSameDenominator
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.FiveCorePoles
variable {K : Type*} [Field K]

/-- Literal disjoint two-coordinate bank: three private differences
and one common extra difference. A single nonzero 2×2 minor forces
the coefficient of the common extra to vanish, then all three others. -/
theorem poles_source_four_bank_independent
    (b d : Fin 3 → Fin 2 → K)
    (hd : ∀ t i, d t i ≠ 0)
    (t₀ : Fin 3) (hdet : d t₀ 0 * b t₀ 1 - d t₀ 1 * b t₀ 0 ≠ 0) :
    Function.Injective (fun p : (Fin 3 → K) × K =>
      fun t i => p.1 t * d t i + p.2 * b t i) := by
  intro x y h
  have hval (t : Fin 3) (i : Fin 2) :
      (x.1 t-y.1 t) * d t i + (x.2-y.2) * b t i = 0 := by
    have hi := congrFun (congrFun h t) i
    change x.1 t*d t i + x.2*b t i = y.1 t*d t i + y.2*b t i at hi
    linear_combination hi
  have he : (x.2-y.2) * (d t₀ 0*b t₀ 1-d t₀ 1*b t₀ 0) = 0 := by
    linear_combination d t₀ 0 * hval t₀ 1 - d t₀ 1 * hval t₀ 0
  have hxy : x.2 = y.2 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hdet)
  apply Prod.ext _ hxy
  funext t
  have hh := hval t 0
  rw [hxy,sub_self,zero_mul,add_zero] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (hd t 0))

/-- On an ordinary t=0 hit, the two physical coefficients are c,-c.
Choosing identical prescribed coefficients a on that pair leaves
one extra affine hole, namely 2a=b₀+b₁. This is the literal source
bank minor, not an independence assumption on a different point. -/
theorem poles_regular_first_pair_nonparallel
    (b₀ b₁ c a : K) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hc : c ≠ 0)
    (ha₀ : a ≠ b₀) (ha₁ : a ≠ b₁)
    (havoid : a+a ≠ b₀+b₁) :
    (c*b₀/(a-b₀))*b₁ - ((-c)*b₁/(a-b₁))*b₀ ≠ 0 := by
  intro h
  have h0 := sub_ne_zero.mpr ha₀
  have h1 := sub_ne_zero.mpr ha₁
  have he : (c*b₀*b₁) * (a+a-(b₀+b₁)) = 0 := by
    field_simp [h0,h1] at h
    linear_combination h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hb₀) hb₁)
    (sub_ne_zero.mpr havoid)) he

/-- For the unmatched source in the n=m+1 case there is no
t=0 hit. Use the spare pair freely; this exact choice rules out
proportionality without altering any prescribed hit coefficients. -/
theorem poles_unmatched_first_pair_nonparallel [CharZero K]
    (b₀ b₁ : K) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) :
    (2*b₁ ≠ 0) ∧ b₀*b₁ - (2*b₁)*b₀ ≠ 0 := by
  refine ⟨mul_ne_zero (by norm_num) hb₁,?_⟩
  have he : b₀*b₁ - (2*b₁)*b₀ = -(b₀*b₁) := by ring
  rw [he]
  exact neg_ne_zero.mpr (mul_ne_zero hb₀ hb₁)

#print axioms poles_unmatched_first_pair_nonparallel
#print axioms poles_source_four_bank_independent
#print axioms poles_regular_first_pair_nonparallel
end RectangularH3.FiveCorePoles
