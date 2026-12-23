import FourActualRootRoster1405
import FourActualChainTest1405
namespace RectangularH3.Four.V24
open Matrix Polynomial Equiv
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The direct actual root witness and exact contiguous-interval consumer
are combined without repeating either accepted proof. -/
theorem actual_interval_interpolation1405 {l q v k J : ℕ}
    (hl:0<l) (hq:0<q) (hv:0<v) (hvl:v<l) (hJ:0<J)
    (hBefore:(J-1)*(q*l+v)<k*l) (hCover:k*l≤J*(q*l+v)) :
    ∃ (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ X₀:ℕ→Fin l→ℂ,
        (∀ i, i<J → ∀ u:Fin (q*l+v),
          dotProduct (ζ u) (fun x=>(intervalPoly1338 X₀ ((i*(q*l+v))/l)
            (intervalWidth1338 l (i*(q*l+v)) (min ((i+1)*(q*l+v)) (k*l))) x).eval (t u))=0) →
        ∀ r, r<k → ∀ x, X₀ r x=0 := by
  obtain ⟨β,t,ζ,hβ,hti,ht0,hζ,hInterp⟩:=actual_root_roster1405 hq hvl
  exact ⟨t,ζ,hti,ht0,hζ,actual_chain_test1405 hl hq hv hvl hJ hBefore hCover β t ζ hβ hInterp⟩

#print axioms actual_interval_interpolation1405
end
end RectangularH3.Four.V24
