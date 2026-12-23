import PaperCycleFullInterpolation1338
import FourPairedProductDegree1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators
open RectangularH3.EvenDivisor
noncomputable section

/-- The central degree-one factor is common to all L/R factors and
all intervals. In particular its actual determinant root roster and
its actual left-kernel covectors are chosen together. -/
theorem paired_central_actual1716 {l:ℕ} (π:Equiv.Perm (Fin l)) :
    ∃ (β tB : Fin l→ℂ) (γ:ℂ) (ζ:Fin l→Fin l→ℂ),
      (∀j,β j≠0) ∧ Function.Injective tB ∧ (∀j,tB j≠0) ∧ γ≠0 ∧
      (cyclicPolyMatrix1338 π β (fun _=>1)).det=C γ*(∏i,(X-C (tB i))) ∧
      (∀i,ζ i≠0 ∧ ∀y:Fin l→ℂ,
        (∃x,((cyclicPolyMatrix1338 π β (fun _=>1)).map (evalRingHom (tB i))).mulVec x=y)
          ↔ dotProduct (ζ i) y=0) := by
  classical
  obtain ⟨t,a,ζ,ht,ht0,ha,hdet,hI⟩ :=
    paperCyclic_full_root_image1338 π (fun _=>1) (fun _=>by decide)
  have hN:(∑ _:Fin l,1)=l:=by simp
  let e:Fin l≃Fin (∑ _:Fin l,1):=finCongr hN.symm
  refine ⟨cycleWeight1338 π (fun _=>1),t∘e,a,ζ∘e,cycleWeight_ne_zero1338 π _,ht.comp e.injective,
    fun i=>ht0 (e i),ha,?_,?_⟩
  · rw [←paper_cycle_matrix_eq1338,hdet]
    congr 1
    exact (Fintype.prod_equiv e (fun i=>X-C (t (e i))) (fun i=>X-C (t i)) (fun _=>rfl)).symm
  · intro i
    rw [←paper_cycle_matrix_eq1338]
    exact hI (e i)

#print axioms paired_central_actual1716
end
end RectangularH3.Four.V24
