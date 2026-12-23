import FourCyclicSchedule1338
import PaperCycleFullInterpolation1338
namespace RectangularH3.Four.V24
open RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Exact §6.12 root roster for the real cyclic shift by v and the real
q/q+1 column degrees, on precisely m'=q*l+v root labels. The same
β,t,ζ are selected once, before arbitrary f and N. -/
theorem actual_root_roster1405 {l q v:ℕ} (hq:0<q) (hvl:v<l) :
    ∃ (β:Fin l→ℂ) (t:Fin (q*l+v)→ℂ) (ζ:Fin (q*l+v)→Fin l→ℂ),
      (∀j,β j≠0) ∧ Function.Injective t ∧ (∀i,t i≠0) ∧ (∀i,ζ i≠0) ∧
      ∀ (f:Fin l→ℂ[X]) (N:ℕ),
        (∀i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0) →
        (∀j,f j=0∨(f j).natDegree<N) →
        ∃ g:Fin l→ℂ[X],
          (cyclicPolyMatrix1338 (cyclicShiftPerm1338 hvl) β (carryDegrees1338 l q v)).mulVec g=f ∧
          ∀j,g j≠0→(g j).natDegree+carryDegrees1338 l q v j<N := by
  let p:=cyclicShiftPerm1338 hvl
  let d:=carryDegrees1338 l q v
  obtain ⟨β,t,ζ,hβ,hti,ht0,hζ,hinterp⟩:=
    paper_cyclic_interpolation1338 p d (carryDegrees_pos1338 hq)
  let e:Fin (q*l+v)≃Fin (∑ j,d j):=finCongr (carryDegrees_sum1338 hvl.le).symm
  refine ⟨β,t∘e,ζ∘e,hβ,hti.comp e.injective,fun i=>ht0 (e i),fun i=>hζ (e i),?_⟩
  intro f N hChecks hf
  apply hinterp f N _ hf
  intro u
  obtain ⟨a,rfl⟩:=e.surjective u
  exact hChecks a

#print axioms actual_root_roster1405
end
end RectangularH3.Four.V24
