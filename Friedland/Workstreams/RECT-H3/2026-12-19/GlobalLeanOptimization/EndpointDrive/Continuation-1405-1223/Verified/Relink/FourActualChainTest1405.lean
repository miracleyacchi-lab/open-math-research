import FourIntervalChainActual1338
import FourCyclicSchedule1338
namespace RectangularH3.Four.V24
open Matrix Polynomial Equiv
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Consume the SAME actual root roster in every real contiguous interval.
The only checks on X₀ are its linear evaluation tests; degree bounds and
forward/backward carry are supplied by the accepted interval chain. -/
theorem actual_chain_test1405 {l q v k J : ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hBefore:(J-1)*(q*l+v)<k*l) (hCover:k*l≤J*(q*l+v))
    (β:Fin l→ℂ) (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ)
    (hβ:∀j,β j≠0)
    (hInterp:∀ (f:Fin l→ℂ[X]) (N:ℕ),
      (∀u,dotProduct (ζ u) (fun x=>(f x).eval (t u))=0) →
      (∀x,f x=0∨(f x).natDegree<N) →
      ∃g:Fin l→ℂ[X],
        (cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v)).mulVec g=f ∧
        ∀x,g x≠0→(g x).natDegree+carryDegrees1338 l q v x<N)
    (X₀:ℕ→Fin l→ℂ)
    (hChecks:∀ i, i<J → ∀ u:Fin (q*l+v),
      dotProduct (ζ u) (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
        (intervalWidth1338 l (i*(q*l+v)) (min ((i+1)*(q*l+v)) (k*l))) x).eval (t u))=0) :
    ∀ r, r<k → ∀ x, X₀ r x=0 := by
  apply interval_chain_actual_zero1338 hl hq hv hvl hJ hBefore hCover
    (cyclicShiftPerm1338 hvl) (cyclic_shift_val1338 hvl) β hβ X₀
  intro i hi
  let W:=intervalWidth1338 l (i*(q*l+v)) (min ((i+1)*(q*l+v)) (k*l))
  let f:=intervalPoly1338 X₀ ((i*(q*l+v))/l) W
  obtain ⟨g,hg,_⟩:=hInterp f W (hChecks i hi)
    (interval_poly_degree1338 X₀ ((i*(q*l+v))/l) W)
  exact ⟨g,hg⟩

#print axioms actual_chain_test1405
end
end RectangularH3.Four.V24
