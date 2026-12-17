import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! MARKED §§3–5: intersection of the genuine ordered-pair rank opens
on one fixed-complement parameter chart. No rank or independence is
assumed at the point returned by the theorem. -/
namespace RectangularH3.MarkedOpen60
open scoped BigOperators

section Chart

variable {R S N A W : Type*} [CommRing R] [CommRing S]
variable [Fintype N] [Fintype A] [DecidableEq N]

/-- Here Q₀ and P are complementary coordinate projections, not
the quotient and owner retraction at the moving parameter value. -/
def fixedNum (Q₀ : Matrix W A R) (P : Matrix N A R) (B : Matrix A N R) :
    Matrix W A R :=
  (P * B).det • Q₀ - (Q₀ * B) * ((P * B).adjugate * P)

noncomputable def fixedChart (Q₀ : Matrix W A R) (P : Matrix N A R) (B : Matrix A N R) :
    Matrix W A R :=
  Q₀ - (Q₀ * B) * ((P * B)⁻¹ * P)

private theorem map_smulM {i j : Type*} (f : R →+* S)
    (t : R) (M : Matrix i j R) : (t • M).map f = f t • M.map f := by
  ext i j
  change f (t * M i j) = f t * f (M i j)
  exact map_mul f _ _

private theorem map_subM {i j : Type*} (f : R →+* S)
    (U V : Matrix i j R) : (U - V).map f = U.map f - V.map f := by
  ext i j
  change f (U i j - V i j) = f (U i j) - f (V i j)
  exact map_sub f _ _

theorem fixedNum_map (f : R →+* S)
    (Q₀ : Matrix W A R) (P : Matrix N A R) (B : Matrix A N R) :
    (fixedNum Q₀ P B).map f = fixedNum (Q₀.map f) (P.map f) (B.map f) := by
  have det_map (U : Matrix N N R) : f U.det = (U.map f).det := f.map_det U
  have adj_map (U : Matrix N N R) : U.adjugate.map f = (U.map f).adjugate :=
    f.map_adjugate U
  simp only [fixedNum, map_subM, map_smulM, Matrix.map_mul, det_map, adj_map]

end Chart

section FieldChart

variable {K N A W : Type*} [Field K]
variable [Fintype N] [Fintype A] [DecidableEq N]

theorem inverse_cleared (U : Matrix N N K) (h : U.det ≠ 0) :
    U.det • U⁻¹ = U.adjugate := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem fixed_cleared
    (Q₀ : Matrix W A K) (P : Matrix N A K) (B : Matrix A N K)
    (h : (P * B).det ≠ 0) :
    fixedNum Q₀ P B = (P * B).det • fixedChart Q₀ P B := by
  unfold fixedNum fixedChart
  rw [smul_sub]
  have he : (P * B).det • ((Q₀ * B) * ((P * B)⁻¹ * P)) =
      (Q₀ * B) * ((P * B).adjugate * P) := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, inverse_cleared (P * B) h]
  rw [he]

end FieldChart

section Coefficients
variable {R K ρ κ W A : Type*} [CommRing R] [Field K]
variable [Fintype W] [Fintype A]

/-- Every MARKED ordered-pair equation is either a literal support
equation or uses a single target quotient evaluated on a test vector. -/
def coefficient (Z : Matrix ρ κ R) (C : ρ → κ → W → A → R)
    (Q : Matrix W A R) : Matrix ρ κ R :=
  fun i j => Z i j + ∑ w, ∑ a, C i j w a * Q w a

def coefficientNum (d : R) (Z : Matrix ρ κ R)
    (C : ρ → κ → W → A → R) (N : Matrix W A R) : Matrix ρ κ R :=
  fun i j => d * Z i j + ∑ w, ∑ a, C i j w a * N w a

/-- Cleared equations still describe precisely the actual quotient
system, not a set of abstract independent rank conditions. -/
theorem coefficientNum_map (f : R →+* K) (d : R) (Z : Matrix ρ κ R)
    (C : ρ → κ → W → A → R) (N : Matrix W A R) (Q : Matrix W A K)
    (hN : N.map f = f d • Q) :
    (coefficientNum d Z C N).map f =
      f d • coefficient (Z.map f) (fun i j w a => f (C i j w a)) Q := by
  ext i j
  have hN' (w : W) (a : A) : f (N w a) = f d * Q w a :=
    congrFun (congrFun hN w) a
  change f (d * Z i j + ∑ w, ∑ a, C i j w a * N w a) =
    f d * (f (Z i j) + ∑ w, ∑ a, f (C i j w a) * Q w a)
  simp only [map_add, map_mul, map_sum, hN', mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro a _
  calc
    f (C i j w a) * (f d * Q w a) = f d * (f (C i j w a) * Q w a) := mul_left_comm _ _ _
end Coefficients

section Open
open MvPolynomial
variable {K σ G : Type*} [Field K] [Infinite K]
variable [Fintype G]

private theorem exists_eval_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ z : σ → K, eval z p ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro z
  simpa using h z

/-- This is existence at one assignment in one affine parameter
space, not an intersection among independently chosen quotients. -/
theorem common_assignment (d : MvPolynomial σ K) (p : G → MvPolynomial σ K)
    (hd : d ≠ 0) (hp : ∀ g, p g ≠ 0) :
    ∃ z : σ → K, eval z d ≠ 0 ∧ ∀ g, eval z (p g) ≠ 0 := by
  classical
  have hprod : (∏ g, p g) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro g _
    exact hp g)
  obtain ⟨z,hz⟩ := exists_eval_ne_zero (mul_ne_zero hd hprod)
  have hh : eval z d ≠ 0 ∧ (∏ g, eval z (p g)) ≠ 0 := by
    simpa only [map_mul, map_prod, mul_ne_zero_iff] using hz
  exact ⟨z,hh.1,fun g => Finset.prod_ne_zero_iff.mp hh.2 g (by simp)⟩

variable {ρ κ : G → Type*} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
variable [∀ g, Fintype (ρ g)] [∀ g, DecidableEq (ρ g)]

omit [Infinite K] in
private theorem left_matrix {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j] (A : Matrix i j K)
    (h : Function.Injective A.mulVec) :
    ∃ L : Matrix j i K, L * A = 1 := by
  have hinj : Function.Injective A.toLin' := h
  obtain ⟨L,hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' L,?_⟩
  rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]

omit [Infinite K] in
private theorem compressed_eval {i j : Type*} [Fintype i] [DecidableEq i] [Fintype j]
    (v : σ → K) (L : Matrix i j K) (N : Matrix j i (MvPolynomial σ K))
    (d : MvPolynomial σ K) (A : Matrix j i K)
    (h : N.map (eval v) = eval v d • A) :
    eval v (((L.map (C (σ := σ))) * N).det) =
      eval v d ^ Fintype.card i * (L * A).det := by
  have hC : (L.map (C (σ := σ))).map (eval v) = L := by
    ext p q
    exact eval_C (f := v) (L p q)
  let M : Matrix i i (MvPolynomial σ K) := L.map C * N
  have hm : M.map (eval v) = eval v d • (L * A) := by
    change ((L.map C) * N).map (eval v) = _
    rw [Matrix.map_mul, hC, h, Matrix.mul_smul]
  calc
    eval v M.det = (M.map (eval v)).det := (eval v).map_det M
    _ = (eval v d • (L * A)).det := congrArg Matrix.det hm
    _ = _ := Matrix.det_smul _ _

/-- The witnesses may be taken on separate local charts. There is one
global polynomial chart condition extra, and each ordered pair uses only
the target denominator den g that occurs in its actual quotient equations.
The point returned is on every chart and every actual coefficient
matrix there is injective. A determinant after constant row compression
avoids having to choose or enumerate maximal minors. -/
theorem exists_common_injective
    (extra : MvPolynomial σ K) (den : G → MvPolynomial σ K)
    (N : (g : G) → Matrix (ρ g) (κ g) (MvPolynomial σ K))
    (actual : (σ → K) → (g : G) → Matrix (ρ g) (κ g) K)
    (hextra : extra ≠ 0)
    (represents : ∀ z g, eval z (den g) ≠ 0 →
      (N g).map (eval z) = eval z (den g) • actual z g)
    (witness : ∀ g, ∃ z : σ → K,
      eval z (den g) ≠ 0 ∧ Function.Injective (actual z g).mulVec) :
    ∃ z, eval z extra ≠ 0 ∧
      ∀ g, eval z (den g) ≠ 0 ∧ Function.Injective (actual z g).mulVec := by
  classical
  have hlocal (g : G) : ∃ (z : σ → K) (L : Matrix (κ g) (ρ g) K),
      eval z (den g) ≠ 0 ∧ L * actual z g = 1 := by
    obtain ⟨z,hz,hi⟩ := witness g
    obtain ⟨L,hL⟩ := left_matrix (actual z g) hi
    exact ⟨z,L,hz,hL⟩
  choose z L hz hL using hlocal
  let p (g : G) : MvPolynomial σ K := ((L g).map C * N g).det
  have hdet (v : σ → K) (g : G) (hv : eval v (den g) ≠ 0) :
      eval v (p g) =
        eval v (den g) ^ Fintype.card (κ g) * (L g * actual v g).det := by
    exact compressed_eval v (L g) (N g) (den g) (actual v g) (represents v g hv)
  have hp (g : G) : p g ≠ 0 := by
    have h : eval (z g) (p g) ≠ 0 := by
      rw [hdet (z g) g (hz g), hL g, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (hz g)
    intro he
    apply h
    rw [he,map_zero]
  have hd (g : G) : den g ≠ 0 := by
    intro he
    apply hz g
    rw [he,map_zero]
  let cert (g : G) := den g * p g
  obtain ⟨v,hv,hvs⟩ := common_assignment extra cert hextra
    (fun g => mul_ne_zero (hd g) (hp g))
  refine ⟨v,hv,?_⟩
  intro g
  have hs : eval v (den g) ≠ 0 ∧ eval v (p g) ≠ 0 := by
    simpa only [cert, map_mul, mul_ne_zero_iff] using hvs g
  refine ⟨hs.1,?_⟩
  have hn := hs.2
  rw [hdet v g hs.1] at hn
  have hunit : IsUnit (L g * actual v g) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hn).2)
  intro u w huw
  apply Matrix.mulVec_injective_of_isUnit hunit
  simpa only [Matrix.mulVec_mulVec] using congrArg (L g).mulVec huw

end Open

#print axioms fixedNum_map
#print axioms fixed_cleared
#print axioms coefficientNum_map
#print axioms common_assignment
#print axioms exists_common_injective
end RectangularH3.MarkedOpen60
