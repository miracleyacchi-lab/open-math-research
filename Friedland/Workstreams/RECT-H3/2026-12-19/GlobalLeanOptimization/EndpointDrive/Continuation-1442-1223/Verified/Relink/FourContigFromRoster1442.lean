import FourActualChainTest1405
import FourContiguousScheduleFromTest1405
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- The exact contiguous check roster, with the real repeated cut-column
label and zero-width padding to d rows. The first two rows are complete
intervals and have width at least two, as required for §6.14 ordinary rows. -/
theorem contiguous_check_from_roster1442 {l q v k d:ℕ}
    (hl:0<l) (hq:0<q) (hv:v<l) (hd:3≤d)
    (hk:q*d<k) (hcap:k*l≤d*(q*l+v))
    (β:Fin l→ℂ) (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ)
    (hβ:∀j,β j≠0)
    (hInterp:∀ (f:Fin l→ℂ[X]) (N:ℕ),
        (∀i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0) →
        (∀j,f j=0∨(f j).natDegree<N) →
        ∃ g:Fin l→ℂ[X],
          (cyclicPolyMatrix1338 (cyclicShiftPerm1338 hv) β (carryDegrees1338 l q v)).mulVec g=f ∧
          ∀j,g j≠0→(g j).natDegree+carryDegrees1338 l q v j<N) :
    ∃ (W:Fin d→ℕ) (col:∀j:Fin d,Fin (W j)→Fin k)
      ,
      2≤W ⟨0,by omega⟩ ∧ 2≤W ⟨1,by omega⟩ ∧
      (∑j,W j)≤k+d-1 ∧
      ∀ X:Fin k→Fin l→ℂ,
        (∀j i,dotProduct (ζ i) (fun x=>∑ s:Fin (W j),t i^s.val*X (col j s) x)=0) → X=0 := by
  obtain ⟨hv0,J,hJ,hJd,hBefore,hCover⟩:=contiguous_interval_count1405 hl hq hv hd hk hcap
  have hKill:=actual_chain_test1405 hl hq hv0 hv (by omega : 0<J) hBefore hCover β t ζ hβ hInterp
  obtain ⟨W,col,hW0,hW1,hSum,hCheck⟩:=contiguous_schedule_from_test1405 hl hq hv hd hv0 hJ hJd hBefore hCover t ζ hKill
  exact ⟨W,col,hW0,hW1,hSum,hCheck⟩

#print axioms contiguous_check_from_roster1442
end
end RectangularH3.Four.V24
