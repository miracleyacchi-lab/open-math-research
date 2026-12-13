import ResearchVerification.Friedland.RectH2.FiniteDeformation
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dimension.Free

/-! Faithful formalization of the common nonempty rank-open argument in
206ad431 §3.2 and 2c864453 §5. These lemmas work on a single polynomial
parameter space. The application to the actual inverse-chart entries
still requires clearing their denominators and checking equivariance.
This is not an unconditional RECT-H2 endpoint. -/
namespace ResearchVerification.Friedland.RectH2.GenericRankOpen

open MvPolynomial Module
open scoped BigOperators
variable {I J P L : Type} [Fintype I] [Fintype J]

/-- Compress the image of an actual matrix to its rank-many coordinates.
The compression is fixed at the chosen witness, not chosen anew at
each other parameter point. -/
theorem rank_compression (A : Matrix I J ℂ) :
    ∃ B : Matrix (Fin A.rank) I ℂ,
      Function.Surjective (B * A).mulVec := by
  classical
  let R := LinearMap.range A.mulVecLin
  let e : R ≃ₗ[ℂ] (Fin A.rank → ℂ) :=
    (Module.finBasis ℂ R).equivFun
  obtain ⟨Q,hQ⟩ := R.exists_isCompl
  let f : (I → ℂ) →ₗ[ℂ] (Fin A.rank → ℂ) :=
    e.toLinearMap.comp (R.projectionOnto Q hQ)
  refine ⟨LinearMap.toMatrix' f,?_⟩
  intro y
  let u : R := e.symm y
  obtain ⟨v,hv⟩ := u.property
  refine ⟨v,?_⟩
  rw [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  change f (A.mulVecLin v)=y
  rw [hv]
  change e (R.projectionOnto Q hQ (u : I → ℂ))=y
  rw [Submodule.projectionOnto_apply_left]
  exact e.apply_symm_apply y

/-- A nonzero polynomial certifies at least the rank at any specified
witness. This is the original nonvanishing-minor argument, expressed
using a fixed image compression followed by the existing checked
surjectivity polynomial. -/
theorem rank_bound_polynomial (M : Matrix I J (MvPolynomial P ℂ))
    (x₀ : P → ℂ) :
    ∃ Q : MvPolynomial P ℂ, Q≠0 ∧
      ∀ x : P → ℂ, eval x Q≠0 →
        (M.map (eval x₀)).rank ≤ (M.map (eval x)).rank := by
  classical
  let A₀ := M.map (eval x₀)
  obtain ⟨B,hB⟩ := rank_compression A₀
  let N := B.map (C : ℂ →+* MvPolynomial P ℂ) * M
  have specialize (x : P → ℂ) :
      N.map (eval x) = B * M.map (eval x) := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial P ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    change (B.map (C : ℂ →+* MvPolynomial P ℂ) * M).map (eval x)=_
    rw [Matrix.map_mul,hconst]
  obtain ⟨Q,hQ,hq⟩ := CommonBorderGlue.surjectivity_polynomial N x₀
    (by rw [specialize]; exact hB)
  refine ⟨Q,hQ,?_⟩
  intro x hx
  have h := hq x hx
  rw [specialize] at h
  have hr : (B * M.map (eval x)).rank = A₀.rank := by
    change finrank ℂ (LinearMap.range (B * M.map (eval x)).mulVecLin)=_
    have hs : Function.Surjective (B * M.map (eval x)).mulVecLin := h
    rw [LinearMap.range_eq_top.mpr hs,finrank_top]
    simp
  have hh := Matrix.rank_mul_le_right B (M.map (eval x))
  rw [hr] at hh
  exact hh

/-- Attainment of the largest rank, including the zero-dimensional
case. Only the finite rank bound is used. -/
theorem exists_rank_maximum (M : Matrix I J (MvPolynomial P ℂ)) :
    ∃ x : P → ℂ, ∀ y : P → ℂ,
      (M.map (eval y)).rank ≤ (M.map (eval x)).rank := by
  classical
  have hb : ∃ n : ℕ, ∀ x : P → ℂ, (M.map (eval x)).rank ≤ n :=
    ⟨Fintype.card I,fun x => Matrix.rank_le_card_height (M.map (eval x))⟩
  let n := Nat.find hb
  have hn : ∀ x : P → ℂ, (M.map (eval x)).rank ≤ n := Nat.find_spec hb
  have hex : ∃ x : P → ℂ, (M.map (eval x)).rank=n := by
    by_cases hzero : n=0
    · refine ⟨fun _ => 0,?_⟩
      have H := hn (fun _ => 0)
      omega
    · by_contra! h
      have hsmall : ∀ x : P → ℂ, (M.map (eval x)).rank ≤ n-1 := by
        intro x
        have H := hn x
        have H' := h x
        omega
      have H := Nat.find_min' hb hsmall
      change n ≤ n-1 at H
      omega
  obtain ⟨x,hx⟩ := hex
  refine ⟨x,?_⟩
  intro y
  rw [hx]
  exact hn y

/-- All finitely many rank inequalities can be realized at the SAME
point, simultaneously with any additional nonzero polynomial
condition (for instance a cleared chart determinant). -/
theorem simultaneous_rank_bounds [Fintype L]
    (M : L → Matrix I J (MvPolynomial P ℂ)) (b : L → ℕ)
    (Q₀ : MvPolynomial P ℂ) (hQ₀ : Q₀≠0)
    (hw : ∀ i : L, ∃ x : P → ℂ, b i ≤ ((M i).map (eval x)).rank) :
    ∃ x : P → ℂ, eval x Q₀≠0 ∧
      ∀ i : L, b i ≤ ((M i).map (eval x)).rank := by
  classical
  choose z hz using hw
  have hcert (i : L) : ∃ Q : MvPolynomial P ℂ, Q≠0 ∧
      ∀ x : P → ℂ, eval x Q≠0 → b i ≤ ((M i).map (eval x)).rank := by
    obtain ⟨Q,hQ,h⟩ := rank_bound_polynomial (M i) (z i)
    exact ⟨Q,hQ,fun x hx => (hz i).trans (h x hx)⟩
  choose Q hQ hbound using hcert
  let R := Q₀ * ∏ i : L,Q i
  have hR : R≠0 := by
    apply mul_ne_zero hQ₀
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i)
  have hex : ∃ x : P → ℂ, eval x R≠0 := by
    by_contra! h
    apply hR
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  change eval x (Q₀ * ∏ i : L,Q i)≠0 at hx
  rw [map_mul,map_prod] at hx
  refine ⟨x,(mul_ne_zero_iff.mp hx).1,?_⟩
  intro i
  exact hbound i x
    ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2) i (Finset.mem_univ i))

/-- Generic maximum ranks coexist; no independently chosen matrix
entries or independent parameter tuples are introduced. -/
theorem simultaneous_maximal_ranks [Fintype L]
    (M : L → Matrix I J (MvPolynomial P ℂ))
    (Q₀ : MvPolynomial P ℂ) (hQ₀ : Q₀≠0) :
    ∃ x : P → ℂ, eval x Q₀≠0 ∧
      ∀ (i : L) (y : P → ℂ),
        ((M i).map (eval y)).rank ≤ ((M i).map (eval x)).rank := by
  classical
  have hex (i : L) := exists_rank_maximum (M i)
  choose z hz using hex
  let b (i : L) := ((M i).map (eval (z i))).rank
  obtain ⟨x,hx,h⟩ := simultaneous_rank_bounds M b Q₀ hQ₀
    (fun i => ⟨z i,le_rfl⟩)
  exact ⟨x,hx,fun i y => (hz i y).trans (h i)⟩

omit [Fintype I] in
/-- The precise final symmetry inference: equal-cardinality supports
are related by permutations of the actual parameter tuple. If each
specialization for one index can be transported to the other and
vice versa, their ranks agree at the common maximum. -/
theorem equal_rank_at_common_maximum
    (M : L → Matrix I J (MvPolynomial P ℂ)) (x : P → ℂ)
    (hmax : ∀ (i : L) (y : P → ℂ),
        ((M i).map (eval y)).rank ≤ ((M i).map (eval x)).rank)
    (i j : L)
    (hij : ∀ y : P → ℂ, ∃ z : P → ℂ,
        ((M i).map (eval y)).rank=((M j).map (eval z)).rank)
    (hji : ∀ y : P → ℂ, ∃ z : P → ℂ,
        ((M j).map (eval y)).rank=((M i).map (eval z)).rank) :
    ((M i).map (eval x)).rank=((M j).map (eval x)).rank := by
  obtain ⟨y,hy⟩ := hij x
  obtain ⟨z,hz⟩ := hji x
  apply le_antisymm
  · rw [hy]
    exact hmax j y
  · rw [hz]
    exact hmax i z

/-- The compact cofactor transfer needs rank opens on one parameter
space for matrices of different sizes. This is the original common
nonvanishing argument, with dependent matrix dimensions. -/
theorem simultaneous_heterogeneous_rank_bounds [Fintype L]
    {Rows Cols : L → Type}
    [∀ i, Fintype (Rows i)] [∀ i, Fintype (Cols i)]
    (M : (i : L) → Matrix (Rows i) (Cols i) (MvPolynomial P ℂ))
    (b : L → ℕ) (Q₀ : MvPolynomial P ℂ) (hQ₀ : Q₀ ≠ 0)
    (hw : ∀ i : L, ∃ x : P → ℂ,
      b i ≤ ((M i).map (eval x)).rank) :
    ∃ x : P → ℂ, eval x Q₀ ≠ 0 ∧
      ∀ i : L, b i ≤ ((M i).map (eval x)).rank := by
  classical
  choose z hz using hw
  have hcert (i : L) : ∃ Q : MvPolynomial P ℂ, Q ≠ 0 ∧
      ∀ x : P → ℂ, eval x Q ≠ 0 → b i ≤ ((M i).map (eval x)).rank := by
    obtain ⟨Q,hQ,h⟩ := rank_bound_polynomial (M i) (z i)
    exact ⟨Q,hQ,fun x hx => (hz i).trans (h x hx)⟩
  choose Q hQ hbound using hcert
  let R := Q₀ * ∏ i : L, Q i
  have hR : R ≠ 0 := by
    apply mul_ne_zero hQ₀
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i)
  have hex : ∃ x : P → ℂ, eval x R ≠ 0 := by
    by_contra! h
    apply hR
    apply MvPolynomial.funext
    intro x
    rw [h x,map_zero]
  obtain ⟨x,hx⟩ := hex
  change eval x (Q₀ * ∏ i : L,Q i) ≠ 0 at hx
  rw [map_mul,map_prod] at hx
  refine ⟨x,(mul_ne_zero_iff.mp hx).1,?_⟩
  intro i
  exact hbound i x
    ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2) i (Finset.mem_univ i))

#print axioms simultaneous_heterogeneous_rank_bounds

#print axioms rank_compression
#print axioms rank_bound_polynomial
#print axioms exists_rank_maximum
#print axioms simultaneous_rank_bounds
#print axioms simultaneous_maximal_ranks
#print axioms equal_rank_at_common_maximum

end ResearchVerification.Friedland.RectH2.GenericRankOpen
