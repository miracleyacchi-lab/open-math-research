import FourPairedActualInterpolation1716
import FourPairedRootBudget1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Classical
noncomputable section

/-- Original paired arithmetic supplies the full repeated-root
interpolation roster: m−δ ordinary donors, δ partners, m=D+b total
labels, and exactly D+2 complete intervals of length m. -/
theorem paired_v24_actual_interpolation1716 {b D k l δ:ℕ}
    (hb:b=k+D+1) (hδ:0<δ) (hδD:δ≤D) (hk:D+3≤k) (hl:D+3≤l)
    (hlm:l<b+D) (hEq:k*l=(b+D)*(D+2)+δ) (hSlack:2*δ+l≤3*D+3) :
    ∃ (t:Fin ((b+D)-δ)→ℂ) (sel:Fin δ↪Fin ((b+D)-δ))
      (ζ:Fin ((b+D)-δ)→Fin l→ℂ) (ξ:Fin δ→Fin l→ℂ),
      Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧ (∀s,ξ s≠0) ∧
      Function.Injective (Matrix.of (fun i j=>ξ i (pairedTailIndex1550 (show δ≤l by omega) j))).mulVec ∧
      ∀ X₀:ℕ→Fin l→ℂ,
        (∀i,i<D+2→∀j,dotProduct (ζ j)
          (fun x=>(intervalPoly1338 X₀ ((i*((b+D)))/l)
            (intervalWidth1338 l (i*((b+D))) ((i+1)*((b+D)))) x).eval (t j))=0) →
        (∀i,i<D+2→∀s,dotProduct (ξ s)
          (fun x=>(intervalPoly1338 X₀ ((i*((b+D)))/l)
            (intervalWidth1338 l (i*((b+D))) ((i+1)*((b+D)))) x).eval (t (sel s)))=0) →
        (∀s,dotProduct (ξ s) (X₀ (k-1))=0) →
        ∀r,r<k→∀x,X₀ r x=0 := by
  obtain ⟨hq,hv,hvl,hm,hRight,hLeft⟩:=
    paired_root_budget1550 hb hδ hδD hk hl hlm hEq hSlack
  let q:=(b+D)/l
  let v:=(b+D)%l
  change b+D=q*l+v at hm
  have hE:k*l=(D+2)*(q*l+v)+δ:=by rw [←hm,mul_comm (D+2)]; exact hEq
  rw [hm]
  exact paired_actual_interpolation1716 (by omega) hq hv hvl (by omega : 0<D+2)
    hδ (by omega) hE hRight hLeft

#print axioms paired_v24_actual_interpolation1716
end
end RectangularH3.Four.V24
