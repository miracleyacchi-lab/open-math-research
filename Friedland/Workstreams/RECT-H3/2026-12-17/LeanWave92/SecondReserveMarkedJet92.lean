import SecondReserveSupport92
import SecondReserveMonic92

/-! Simultaneous first-order compensation of arbitrary right-hand sides
in the retained equations. At preserved marked products both factors are
held fixed. This is a jet statement, not an implicit-function theorem. -/
namespace RectangularH3.SecondReserve90
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

noncomputable def factorContact92 (f g df dg : K[X]) (x : K) : K :=
  df.eval x * g.eval x + f.eval x * dg.eval x

theorem fixed_mark_jets92 (I J R : Finset K) (hIJ : Disjoint I J) (hR : R⊆I∪J)
    (r : K) (hr : r∉I∪J) (marked : Set (TruncIdx91 I J R))
    (rhs : TruncIdx91 I J R → ↥R → K) (hm : ∀ i∈marked, rhs i=0) :
    ∃ du dv : TruncIdx91 I J R → K[X],
      (∀ i∈marked, du i=0 ∧ dv i=0) ∧
      (∀ i k, I.card≤k → (du i).coeff k=0) ∧
      (∀ i k, J.card≤k → (dv i).coeff k=0) ∧
      ∀ i (t : ↥R), factorContact92
        (truncFactors91 I J R r i).1 (truncFactors91 I J R r i).2 (du i) (dv i) t.val = rhs i t := by
  classical
  have each (i : TruncIdx91 I J R) : ∃ u v : K[X],
      (i∈marked → u=0 ∧ v=0) ∧ (∀ k≥I.card,u.coeff k=0) ∧ (∀ k≥J.card,v.coeff k=0) ∧
      ∀ t : ↥R, factorContact92 (truncFactors91 I J R r i).1 (truncFactors91 I J R r i).2 u v t.val =
        rhs i t := by
    by_cases hi : i∈marked
    · exact ⟨0,0,fun _ => ⟨rfl,rfl⟩,by simp,by simp,by simp [factorContact92,hm i hi]⟩
    · obtain ⟨S,T,hd,hs,hI,hJ,he⟩ := trunc_supports92 I J R hIJ hR r hr i
      obtain ⟨u,v,hu,hv,hw⟩ := contact_monic_onto92 S T R hd hs (rhs i)
      rw [hI] at hu
      rw [hJ] at hv
      refine ⟨u,v,fun h => (hi h).elim,hu,hv,?_⟩
      intro t
      rw [he]
      exact hw t
  choose u v huv hu hv h using each
  exact ⟨u,v,huv,hu,hv,h⟩

#print axioms fixed_mark_jets92
end RectangularH3.SecondReserve90
