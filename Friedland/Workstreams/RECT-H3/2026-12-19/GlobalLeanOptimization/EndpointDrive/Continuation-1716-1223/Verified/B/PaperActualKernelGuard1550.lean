import PaperActualKernelJoin1550
import SharedSpineActualMatrixCoordinatePivot
import Mathlib.Algebra.MvPolynomial.Eval

namespace RectangularH3.PaperPencil
open Matrix Polynomial Module LinearMap MvPolynomial RectangularH3.SharedSpine.Literal
noncomputable section
variable {M N S : Type} [Fintype M] [Fintype N]

/-- The genuine maximum-rank physical kernel family.  Its raw parameter
u includes all original pair and coefficient variables; the kernel
coordinates are the actual vectors, not a separately chosen witness. -/
def paperKernelHit1550 (A : Matrix M N (MvPolynomial S ℂ)) (mu : ℕ)
    (q : MvPolynomial (S⊕N) ℂ) : Prop :=
  ∃ (u : S→ℂ) (F : N→ℂ),
    (A.map (eval u)).rank=mu ∧ (A.map (eval u))*ᵥ F=0 ∧
      eval (Sum.elim u F) q≠0

/-- Nonzero tests witnessed on the same polynomial maximum-rank kernel
family are simultaneously realizable.  Connect the actual two witnesses
by an affine raw line and a genuine polynomial kernel section. A fixed
max-rank pivot and both original test polynomials have finitely many
bad parameter values; therefore choose one parameter satisfying all.
This is the exact operation needed when a special physical raw record
supplies a nonzero pullback but generic kernel ranks are attained
elsewhere. -/
theorem paper_actual_kernel_test_product1550
    (A : Matrix M N (MvPolynomial S ℂ)) (mu : ℕ)
    (hMax : ∀u : S→ℂ,(A.map (eval u)).rank≤mu)
    (q0 q1 : MvPolynomial (S⊕N) ℂ)
    (h0 : paperKernelHit1550 A mu q0) (h1 : paperKernelHit1550 A mu q1) :
    paperKernelHit1550 A mu (q0*q1) := by
  classical
  obtain ⟨u0,F0,hr0,hF0,hq0⟩ := h0
  obtain ⟨u1,F1,hr1,hF1,hq1⟩ := h1
  let raw (s : S) : ℂ[X] := Polynomial.C (u0 s)+Polynomial.X*Polynomial.C (u1 s-u0 s)
  let u (t : ℂ) (s : S) := (raw s).eval t
  have hu0 : u 0=u0 := by funext s; simp [u,raw]
  have hu1 : u 1=u1 := by funext s; simp [u,raw]
  let B := A.map (eval₂Hom Polynomial.C raw)
  have hB (t : ℂ) : B.map (Polynomial.evalRingHom t)=A.map (eval (u t)) := by
    ext i j
    change (Polynomial.evalRingHom t) (eval₂Hom Polynomial.C raw (A i j))=_
    rw [MvPolynomial.map_eval₂Hom]
    rw [show (Polynomial.evalRingHom t).comp Polynomial.C=RingHom.id ℂ by ext; simp]
    rfl
  have hBr0 : (B.map (Polynomial.evalRingHom 0)).rank=mu := by rw [hB,hu0,hr0]
  have hBr1 : (B.map (Polynomial.evalRingHom 1)).rank=mu := by rw [hB,hu1,hr1]
  have hMaxB (t : ℂ) : (B.map (Polynomial.evalRingHom t)).rank≤
      (B.map (Polynomial.evalRingHom 0)).rank := by rw [hB,hBr0]; exact hMax _
  have hf0 : (B.map (Polynomial.evalRingHom 0))*ᵥF0=0 := by rwa [hB,hu0]
  have hf1 : (B.map (Polynomial.evalRingHom 1))*ᵥF1=0 := by rwa [hB,hu1]
  obtain ⟨F,hfB0,hfB1,hF⟩ := paper_actual_kernel_join1550 B hMaxB (hBr1.trans hBr0.symm) F0 F1 hf0 hf1
  obtain ⟨I,J,hJ,eR,eC,hdet⟩ := actual_matrix_rank_coordinate_pivot
    (B.map (Polynomial.evalRingHom 0)) mu hBr0
  let d := (B.submatrix (fun i=>eR (.inl i)) (fun j=>eC (.inl j))).det
  have hd (t : ℂ) : d.eval t=((B.map (Polynomial.evalRingHom t)).submatrix
        (fun i=>eR (.inl i)) (fun j=>eC (.inl j))).det :=
    (Polynomial.evalRingHom t).map_det _
  have hd0 : d≠0 := by
    intro he
    exact hdet (by rw [←hd,he,Polynomial.eval_zero])
  let read (q : MvPolynomial (S⊕N) ℂ) := eval₂Hom Polynomial.C (Sum.elim raw F) q
  have hread (t : ℂ) (q : MvPolynomial (S⊕N) ℂ) :
      (read q).eval t=eval (Sum.elim (u t) (fun n=>(F n).eval t)) q := by
    change (Polynomial.evalRingHom t) (eval₂Hom Polynomial.C (Sum.elim raw F) q)=_
    rw [MvPolynomial.map_eval₂Hom]
    rw [show (Polynomial.evalRingHom t).comp Polynomial.C=RingHom.id ℂ by ext; simp]
    have he : (fun i=>(Polynomial.evalRingHom t) (Sum.elim raw F i))=
        Sum.elim (u t) (fun n=>(F n).eval t) := by
      funext j
      cases j <;> rfl
    rw [he]
    rfl
  have hq0' : read q0≠0 := by
    intro he
    have hh := hread 0 q0
    rw [he,Polynomial.eval_zero,hu0,show (fun n=>(F n).eval 0)=F0 from funext hfB0] at hh
    exact hq0 hh.symm
  have hq1' : read q1≠0 := by
    intro he
    have hh := hread 1 q1
    rw [he,Polynomial.eval_zero,hu1,show (fun n=>(F n).eval 1)=F1 from funext hfB1] at hh
    exact hq1 hh.symm
  let R := d*read q0*read q1
  have hR : R≠0 := mul_ne_zero (mul_ne_zero hd0 hq0') hq1'
  obtain ⟨t,ht⟩ : ∃ t : ℂ,R.eval t≠0 := by
    by_contra! h
    exact hR (Polynomial.eq_zero_of_infinite_isRoot R (by
      apply Set.infinite_univ.mono
      intro t _
      exact h t))
  simp only [R,Polynomial.eval_mul,mul_ne_zero_iff] at ht
  have hlow := Matrix.rank_submatrix_le (B.map (Polynomial.evalRingHom t))
    (fun i=>eR (.inl i)) (fun j=>eC (.inl j))
  rw [Matrix.rank_of_det_ne_zero (hd t ▸ ht.1.1),Fintype.card_fin,hB] at hlow
  refine ⟨u t,fun n=>(F n).eval t,le_antisymm (hMax _) hlow,?_,?_⟩
  · rw [←hB]
    exact hF t
  · rw [map_mul,←hread,←hread]
    exact mul_ne_zero ht.1.2 ht.2

#print axioms paperKernelHit1550
#print axioms paper_actual_kernel_test_product1550
end
end RectangularH3.PaperPencil
