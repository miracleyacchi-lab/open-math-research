import FourWholeWidthBudget1405
import FourIntervalCoefficients1338
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- In the whole-column branch of V24 6.11, assign every original column
exactly once to a row of width at most q; the common actual roots and
covectors kill the same unknown X on all rows. No independent duplicate
copy of a column is supplied. -/
theorem whole_check_from_roster1405 {l q v k d:ℕ} (hq:0<q) (hvl:v<l)
    (hd:0<d) (hk:d≤k) (hcap:k≤q*d)
    (β:Fin l→ℂ) (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ)
    (hβ:∀j,β j≠0)
    (hInterp:∀ (f:Fin l→ℂ[X]) (N:ℕ),
      (∀i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0) →
      (∀j,f j=0∨(f j).natDegree<N) →
      ∃ g:Fin l→ℂ[X],
        (cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v)).mulVec g=f ∧
        ∀j,g j≠0→(g j).natDegree+carryDegrees1338 l q v j<N) :
    ∃ (W:Fin d→ℕ) (col:∀j:Fin d,Fin (W j)→Fin k)
      , (∀j,0<W j ∧ W j≤q) ∧ (∑j,W j)=k ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0) → X=0 := by
  classical
  obtain ⟨W,hW,hSum⟩:=whole_width_budget1405 hd hk hcap
  have hcard:Fintype.card (Sigma fun j:Fin d=>Fin (W j))=Fintype.card (Fin k) := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hSum
  let e: (Sigma fun j:Fin d=>Fin (W j))≃Fin k := Fintype.equivOfCardEq hcard
  let col:∀j:Fin d,Fin (W j)→Fin k:=fun j s=>e ⟨j,s⟩
  refine ⟨W,col,hW,hSum,?_⟩
  intro X hChecks
  have hzero (j:Fin d) (s:Fin (W j)) (x:Fin l) : X (col j s) x=0 := by
    let X₀:ℕ→Fin l→ℂ:=fun r x=>if hr:r<W j then X (col j ⟨r,hr⟩) x else 0
    let f:=intervalPoly1338 X₀ 0 (W j)
    have hf (i:Fin (q*l+v)) (x:Fin l) : (f x).eval (t i)=
        ∑ s:Fin (W j),t i^s.val*X (col j s) x := by
      unfold f intervalPoly1338
      simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,zero_add,X₀]
      apply Finset.sum_congr rfl
      intro s _
      rw [dif_pos s.isLt,mul_comm]
    have htest (i:Fin (q*l+v)) : dotProduct (ζ i) (fun x=>(f x).eval (t i))=0 := by
      simpa only [hf] using hChecks j i
    obtain ⟨g,hg,hdegree⟩:=hInterp f (W j) htest (interval_poly_degree1338 X₀ 0 (W j))
    have hfd:∀i,((cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β
      (carryDegrees1338 l q v))*ᵥg) i=0 ∨
      natDegree (((cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β
      (carryDegrees1338 l q v))*ᵥg) i)<W j := by rw [hg];exact interval_poly_degree1338 X₀ 0 (W j)
    have hz:f=0:=hg.symm.trans (cyclic_width_le_q_zero1338 hq (hW j).2 _ β hβ g hfd)
    have hc:=congrArg (fun F:Fin l→ℂ[X]=>(F x).coeff s.val) hz
    change (intervalPoly1338 X₀ 0 (W j) x).coeff s.val=0 at hc
    rw [interval_poly_coeff1338,if_pos s.isLt,zero_add] at hc
    simpa [X₀,s.isLt] using hc
  funext r x
  obtain ⟨⟨j,s⟩,hr⟩:=e.surjective r
  change col j s=r at hr
  rw [←hr]
  exact hzero j s x

#print axioms whole_check_from_roster1405
end
end RectangularH3.Four.V24
