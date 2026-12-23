import PaperPolynomialKernelFrame1442

namespace RectangularH3.PaperPencil
open Matrix Polynomial LinearMap Module
noncomputable section
variable {M N : Type} [Fintype M] [Fintype N]

/-- Two original maximum-rank kernel points on the same polynomial
matrix pencil can be joined by one polynomial kernel section.
This avoids assuming that unrelated local witnesses already share
a coordinate chart. The endpoints are exactly the prescribed physical
vectors. -/
theorem paper_actual_kernel_join1550 (A : Matrix M N ℂ[X])
    (hMax : ∀t : ℂ,(A.map (Polynomial.evalRingHom t)).rank≤(A.map (Polynomial.evalRingHom 0)).rank)
    (hRank : (A.map (Polynomial.evalRingHom 1)).rank=(A.map (Polynomial.evalRingHom 0)).rank)
    (F0 F1 : N→ℂ) (h0 : (A.map (Polynomial.evalRingHom 0))*ᵥF0=0)
    (h1 : (A.map (Polynomial.evalRingHom 1))*ᵥF1=0) :
    ∃ F : N→ℂ[X],(∀n,(F n).eval 0=F0 n) ∧
      (∀n,(F n).eval 1=F1 n) ∧
      ∀t,(A.map (Polynomial.evalRingHom t))*ᵥ(fun n=>(F n).eval t)=0 := by
  classical
  obtain ⟨B,q,hq,hker,hB⟩ := paper_polynomial_kernel_frame1442 A hMax
  have hMem : F0∈LinearMap.range (B.map (Polynomial.evalRingHom 0)).mulVecLin := by
    rw [(hB 0 hq).1]
    exact LinearMap.mem_ker.mpr h0
  obtain ⟨c0,hc0⟩ := hMem
  let v0 := B*ᵥ(fun i=>Polynomial.C (c0 i))
  have hv0 (t : ℂ) : (fun n=>(v0 n).eval t)=(B.map (Polynomial.evalRingHom t))*ᵥc0 := by
    funext n
    exact (RingHom.map_mulVec (Polynomial.evalRingHom t) B _ n).trans (by
      simp [Function.comp_def])
  let A' := A.map (fun p=>p.comp (1-Polynomial.X))
  have hA (t : ℂ) : A'.map (Polynomial.evalRingHom t)=A.map (Polynomial.evalRingHom (1-t)) := by
    ext i j
    simp [A',Polynomial.eval_comp]
  have hMax' (t : ℂ) : (A'.map (Polynomial.evalRingHom t)).rank≤(A'.map (Polynomial.evalRingHom 0)).rank := by
    rw [hA,hA,sub_zero,hRank]
    exact hMax _
  obtain ⟨C,r,hr,hker',hC⟩ := paper_polynomial_kernel_frame1442 A' hMax'
  have hMem' : F1∈LinearMap.range (C.map (Polynomial.evalRingHom 0)).mulVecLin := by
    rw [(hC 0 hr).1]
    apply LinearMap.mem_ker.mpr
    rw [hA,sub_zero]
    exact h1
  obtain ⟨c1,hc1⟩ := hMem'
  let v1 := C*ᵥ(fun i=>Polynomial.C (c1 i))
  have hv1 (t : ℂ) : (fun n=>(v1 n).eval t)=(C.map (Polynomial.evalRingHom t))*ᵥc1 := by
    funext n
    exact (RingHom.map_mulVec (Polynomial.evalRingHom t) C _ n).trans (by
      simp [Function.comp_def])
  have hz0 (t : ℂ) : (A.map (Polynomial.evalRingHom t))*ᵥ(fun n=>(v0 n).eval t)=0 := by
    rw [hv0]
    exact LinearMap.mem_ker.mp (hker t ⟨c0,rfl⟩)
  have hz1 (t : ℂ) : (A.map (Polynomial.evalRingHom t))*ᵥ(fun n=>(v1 n).eval (1-t))=0 := by
    rw [hv1]
    have hh := LinearMap.mem_ker.mp (hker' (1-t) ⟨c1,rfl⟩)
    change (A'.map (Polynomial.evalRingHom (1-t)))*ᵥ_ = 0 at hh
    rwa [hA,sub_sub_cancel] at hh
  let F (n : N) := (1-Polynomial.X)*v0 n+Polynomial.X*(v1 n).comp (1-Polynomial.X)
  refine ⟨F,?_,?_,?_⟩
  · intro n
    have h := congrFun ((hv0 0).trans hc0) n
    simpa [F,Polynomial.eval_comp] using h
  · intro n
    have h := congrFun ((hv1 0).trans hc1) n
    simpa [F,Polynomial.eval_comp] using h
  · intro t
    have hF : (fun n=>(F n).eval t) = (1-t) • (fun n=>(v0 n).eval t) +
      t • (fun n=>(v1 n).eval (1-t)) := by
      funext n
      simp [F,Polynomial.eval_comp]
    rw [hF,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hz0,hz1,smul_zero,smul_zero,add_zero]

#print axioms paper_actual_kernel_join1550
end
end RectangularH3.PaperPencil
