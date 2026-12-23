import SharedSpineActualMatrixCoordinatePivot
import SharedSpineFixedPivotPrescribedJet
import SharedSpineFixedPivotMinors
import Mathlib.Algebra.CharZero.Infinite

namespace RectangularH3.PaperPencil
open Matrix Polynomial Module
open RectangularH3.SharedSpine RectangularH3.SharedSpine.Literal

/-- V24 7.1 actual coefficient-matrix pencil.  This constructs
the exact polynomial kernel curve using the existing actual coordinate
pivot and prescribed-jet kernel section. -/
theorem paper_matrix_kernel_jet1405 {I J : Type} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ)
    (hMax : ∀ t : ℂ, (A+t • B).rank≤A.rank)
    (f x : J → ℂ) (hf : A*ᵥf=0) (hx : A*ᵥx+B*ᵥf=0) :
    ∃ N : J → ℂ[X], (∀ t : ℂ, (A+t • B)*ᵥ(fun j=>(N j).eval t)=0) ∧
      (∀ j, (N j).eval 0=f j) ∧ ∀ j, (N j).coeff 1=x j := by
  classical
  let AP : Matrix I J ℂ[X] := fun i j=>C (A i j)+X*C (B i j)
  have he (t : ℂ) : AP.map (Polynomial.evalRingHom t)=A+t • B := by
    ext i j
    change (C (A i j)+X*C (B i j)).eval t=A i j+t*B i j
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have h0 : AP.map (Polynomial.evalRingHom 0)=A := by simpa using he 0
  have h1 : AP.map (fun p=>p.coeff 1)=B := by
    ext i j
    change (C (A i j)+X*C (B i j)).coeff 1=B i j
    simp
  obtain ⟨I',J',hJ',er,ec,hPivot⟩ := actual_matrix_rank_coordinate_pivot A A.rank rfl
  let _ : Fintype J' := hJ'
  let C₀ := AP.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))
  let C₁ := AP.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inr j))
  let D₀ := AP.submatrix (fun i=>er (.inr i)) (fun j=>ec (.inl j))
  let D₁ := AP.submatrix (fun i=>er (.inr i)) (fun j=>ec (.inr j))
  have hblock : AP.submatrix er ec=Matrix.fromBlocks C₀ C₁ D₀ D₁ := by
    ext (i|i) (j|j) <;> rfl
  have hB : (C₀.map (Polynomial.evalRingHom 0)).det≠0 := by
    change ((AP.map (Polynomial.evalRingHom 0)).submatrix
      (fun i=>er (.inl i)) (fun j=>ec (.inl j))).det≠0
    rwa [h0]
  have hr (t : ℂ) (_ : t∈Set.univ) :
      (AP.map (Polynomial.evalRingHom t)).rank≤Fintype.card (Fin A.rank) := by
    rw [he,Fintype.card_fin]
    exact hMax t
  have hm := bordered_minors_zero_of_infinite_rank_bound AP er ec C₀ C₁ D₀ D₁ hblock
    Set.univ Set.infinite_univ hr
  obtain ⟨N,hN,hN0,hN1⟩ := fixed_pivot_section_original_jet AP er ec C₀ C₁ D₀ D₁
    hblock hm hB f x (by rwa [h0]) (by rwa [h0,h1])
  refine ⟨N,?_,hN0,hN1⟩
  intro t
  rw [←he]
  funext i
  have hn := congrFun hN i
  change (∑ j, AP i j * N j)=0 at hn
  have ht := congrArg (Polynomial.eval t) hn
  change ∑ j, (AP i j).eval t*(N j).eval t=0
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_zero] using ht

#print axioms paper_matrix_kernel_jet1405
end RectangularH3.PaperPencil
