import PaperCycleRootImage1338
import FourPolyMatrixImage1338
import FourCyclicPolynomialDegree1338
namespace RectangularH3.EvenDivisor
open Matrix Polynomial Equiv
open scoped BigOperators Classical
noncomputable section
open RectangularH3.Four.V24

theorem paper_cycle_matrix_eq1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ) :
    paperCyclicMatrix1338 p d = cyclicPolyMatrix1338 p (cycleWeight1338 p d) d := by
  ext i j
  simp [paperCyclicMatrix1338,cycleColumnMatrix1338,cyclicPolyMatrix1338, Matrix.one_apply, Matrix.add_apply]

/-- Complete §6.12 common interpolation witness: the same actual root
labels and actual left covectors work for every interval polynomial f.
The exact polynomial image and weighted degree bounds are the previously
accepted E-consumers, applied to the actual determinant/root witness. -/
theorem paper_cyclic_interpolation1338 {l : ℕ} (p : Perm (Fin l)) (d : Fin l→ℕ)
    (hd : ∀ j,0<d j) :
    ∃ (β : Fin l→ℂ) (t : Fin (∑ j,d j)→ℂ) (ζ : Fin (∑ j,d j)→Fin l→ℂ),
      (∀ j,β j≠0) ∧ Function.Injective t ∧ (∀ i,t i≠0) ∧ (∀ i,ζ i≠0) ∧
      ∀ (f : Fin l→ℂ[X]) (N:ℕ),
        (∀ i,dotProduct (ζ i) (fun j=>(f j).eval (t i))=0) →
        (∀ j,f j=0∨(f j).natDegree<N) →
        ∃ g : Fin l→ℂ[X],
          (cyclicPolyMatrix1338 p β d).mulVec g=f ∧
          ∀ j,g j≠0→(g j).natDegree+d j<N := by
  classical
  obtain ⟨t,a,ζ,ht,ht0,ha,hdet,hroot⟩:=paperCyclic_full_root_image1338 p d hd
  refine ⟨cycleWeight1338 p d,t,ζ,cycleWeight_ne_zero1338 p d,ht,ht0,(fun i=>(hroot i).1),?_⟩
  intro f N hc hf
  have hev (i : Fin (∑ j,d j)) : ∃ g : Fin l→ℂ,
      (paperCyclicMatrix1338 p d).map (evalRingHom (t i)) *ᵥ g =
        fun j=>(f j).eval (t i) := ((hroot i).2 _).mpr (hc i)
  obtain ⟨g,hg⟩:=poly_matrix_image_of_simple_root_checks1338
    (paperCyclicMatrix1338 p d) f t ht a ha hdet hev
  rw [paper_cycle_matrix_eq1338] at hg
  refine ⟨g,hg,cyclic_poly_degree_bound1338 p (cycleWeight1338 p d) d
    (cycleWeight_ne_zero1338 p d) hd g ?_⟩
  rw [hg]
  exact hf

#print axioms paper_cyclic_interpolation1338
end
end RectangularH3.EvenDivisor
