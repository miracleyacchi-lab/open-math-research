import SecondPhysicalCovector93
import Mathlib.Algebra.Polynomial.Roots

/-! Recognize simultaneous open conditions on the actual retained-product arc.
A first-order detection suffices even when every tested value vanishes initially. -/
namespace RectangularH3.SecondReserve90
open Polynomial
open scoped Polynomial BigOperators
variable {K U : Type} [Field K] [DecidableEq K] [Infinite K] [Fintype U]

omit [DecidableEq K] in
theorem exists_transverse_parameter94 (g : K[X]) (hg : g ≠ 0) (P : U → K[X])
    (hP : ∀ u, (P u).derivative.eval 0 ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ g.eval s ≠ 0 ∧ ∀ u, (P u).eval s ≠ 0 := by
  classical
  let Q := X * g * ∏ u, P u
  have hn (u : U) : P u ≠ 0 := by
    intro hz
    exact hP u (by simp [hz])
  have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero hg) (Finset.prod_ne_zero_iff.mpr (fun u _ => hn u))
  obtain ⟨s,hs⟩ : ∃ s : K, Q.eval s ≠ 0 := by
    by_contra! h
    exact hQ (Polynomial.zero_of_eval_zero _ h)
  simp only [Q,eval_mul,eval_X,mul_ne_zero_iff] at hs
  have hh : (∏ u, (P u).eval s) ≠ 0 := by
    change (∏ u, (evalRingHom s) (P u)) ≠ 0
    rw [← map_prod]
    exact hs.2
  exact ⟨s,hs.1.1,hs.1.2,fun u => Finset.prod_ne_zero_iff.mp hh u (Finset.mem_univ _)⟩

theorem physical_transverse94 (I J R : Finset K) (hIJ : Disjoint I J)
    (hR : R ⊆ I ∪ J) (r : K) (hr : r ∉ I ∪ J) (marked : Set (TruncIdx91 I J R))
    (w : ↥R → K) (t₀ : ↥R) (hw : w t₀ ≠ 0)
    (dc : CoeffGrid91 I.card J.card → K)
    (hm : ∀ i ∈ marked, ∑ j, truncCoeff91 I J R r i j * dc j = 0)
    (F : U → CoeffGrid91 I.card J.card → K)
    (hF : ∀ u, ∑ j, F u j * dc j ≠ 0) :
    ∃ (V : TruncIdx91 I J R → CoeffGrid91 I.card J.card → K[X])
      (ψ : CoeffGrid91 I.card J.card → K[X]),
      (∀ i, ∃ f g df dg : K[X], V i = productArc93 I.card J.card f g df dg) ∧
      (∀ i j, (V i j).eval 0 = truncCoeff91 I J R r i j) ∧
      (∀ i ∈ marked, ∀ s : K, ∀ j, (V i j).eval s = truncCoeff91 I J R r i j) ∧
      (∀ s i, ∑ j, (V i j).eval s * (ψ j).eval s = 0) ∧
      (∀ j, (ψ j).eval 0 = coefOfNodes93 R I.card J.card w j) ∧
      (∀ j, (ψ j).derivative.eval 0 = dc j) ∧
      ∀ g : K[X], g ≠ 0 → ∃ s : K, s ≠ 0 ∧ g.eval s ≠ 0 ∧
        ∀ u, ∑ j, F u j * (ψ j).eval s ≠ 0 := by
  obtain ⟨V,ψ,hV,h0,hfix,hprod,hψ,hψ'⟩ := physical_marked_covector93 I J R
    hIJ hR r hr marked w t₀ hw dc hm
  refine ⟨V,ψ,hV,h0,hfix,hprod,hψ,hψ',fun g hg => ?_⟩
  let P (u : U) : K[X] := ∑ j, C (F u j) * ψ j
  have hP (u : U) : (P u).derivative.eval 0 ≠ 0 := by
    simpa only [P,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,hψ'] using hF u
  obtain ⟨s,hs,hg',hPs⟩ := exists_transverse_parameter94 g hg P hP
  exact ⟨s,hs,hg',fun u => by simpa only [P,eval_finsetSum,eval_mul,eval_C] using hPs u⟩

#print axioms physical_transverse94
end RectangularH3.SecondReserve90
