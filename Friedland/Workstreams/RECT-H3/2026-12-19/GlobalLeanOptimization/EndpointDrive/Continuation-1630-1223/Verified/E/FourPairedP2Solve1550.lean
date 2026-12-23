import FourPairedMarkedFrame1520
import Mathlib.Algebra.Polynomial.Roots
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Numerator of the actual completed reciprocal row with the zeroth
moment removed, in parameter x=1/A0. It has constant term the first
moment, with no appeal to an unformalized analytic limit. -/
def pairedRecipNumerator1550 {M:ℕ} (t w y:Fin M→ℂ) : ℂ[X] :=
  ∑ i:Fin M,C (t i*w i*y i)*(∏ j ∈ Finset.univ.erase i, (1-C (t j)*X))

theorem paired_recip_numerator_zero1550 {M:ℕ} (t w y:Fin M→ℂ) :
    (pairedRecipNumerator1550 t w y).eval 0 = ∑ i,t i*w i*y i := by
  classical
  simp [pairedRecipNumerator1550,eval_finsetSum,eval_prod]

theorem paired_recip_numerator_read1550 {M:ℕ} (t w y:Fin M→ℂ)
    (hY:∑ i,w i*y i=0) (x:ℂ) (hx:∀ i,1-t i*x≠0) :
    (∏ i:Fin M,(1-t i*x))*(∑ i:Fin M,(w i*y i)/(1-t i*x))=
      x*(pairedRecipNumerator1550 t w y).eval x := by
  classical
  let P:ℂ:=∏ i:Fin M,(1-t i*x)
  have hprod (i:Fin M):P=(∏ j ∈ Finset.univ.erase i, (1-t j*x))*(1-t i*x) :=
    (Finset.prod_erase_mul Finset.univ (fun j:Fin M=>1-t j*x) (Finset.mem_univ i)).symm
  have hs:(∑ i:Fin M,(w i*y i)/(1-t i*x))=∑ i:Fin M,(w i*y i+x*(t i*w i*y i)/(1-t i*x)) := by
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hx i]
    ring
  rw [hs,Finset.sum_add_distrib,hY,zero_add]
  change P*(∑ i:Fin M,x*(t i*w i*y i)/(1-t i*x))=_
  rw [Finset.mul_sum]
  simp only [pairedRecipNumerator1550,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_one,eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hprod i,mul_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (hx i)]
  ring

/-- §6.21 actual inverse-A0 system. The matrix consists of the marked
ordinary frame's predecessor-row first moments, not abstract free
matrix entries. If these first moments are the identity, a common
finite nonzero x avoiding all pole values and making the matrix
invertible exists. This is the P2 predecessor image solve. -/
theorem paired_recip_predecessor_open1550 {M D:ℕ}
    (t:Fin M→ℂ) (w y:Fin D→Fin M→ℂ)
    (hY:∀ j k,∑ i,w j i*y k i=0)
    (hMom:∀ j k,∑ i,t i*w j i*y k i=if j=k then 1 else 0) :
    ∃x:ℂ,x≠0 ∧ (∀i:Fin M,1-t i*x≠0) ∧
      (Matrix.of (fun j k=>∑ i,w j i*y k i/(1-t i*x))).det≠0 := by
  classical
  let H : Matrix (Fin D) (Fin D) ℂ[X] :=
    Matrix.of (fun j k=>pairedRecipNumerator1550 t (w j) (y k))
  have hH0:H.map (evalRingHom 0)=1 := by
    ext j k
    change (pairedRecipNumerator1550 t (w j) (y k)).eval 0=_
    rw [paired_recip_numerator_zero1550,hMom,Matrix.one_apply]
  have hd0:H.det.eval 0=1 := by
    change (evalRingHom 0) H.det=1
    rw [RingHom.map_det]
    change (H.map (evalRingHom 0)).det=1
    rw [hH0,Matrix.det_one]
  let P:ℂ[X]:=X*(∏i:Fin M,(1-C (t i)*X))*H.det
  have hP:P≠0 := by
    refine mul_ne_zero (mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ he=>?_))) ?_
    · have hh:=congrArg (fun f:ℂ[X]=>f.eval 0) he
      simp at hh
    · intro he
      rw [he,Polynomial.eval_zero] at hd0
      exact zero_ne_one hd0
  obtain ⟨x,hx⟩:∃x:ℂ,P.eval x≠0 := by
    by_contra! hh
    apply hP
    apply eq_zero_of_infinite_isRoot
    have he:{a:ℂ|P.IsRoot a}=Set.univ:=by
      ext a
      simp [IsRoot,hh a]
    rw [he]
    exact Set.infinite_univ
  have hp : x*(∏ i:Fin M,(1-t i*x))*H.det.eval x≠0 := by
    simpa [P,eval_prod] using hx
  have hx0:x≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).1
  have hprod:(∏ i:Fin M,(1-t i*x))≠0:=(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).1).2
  have hHd:H.det.eval x≠0:=(mul_ne_zero_iff.mp hp).2
  have hden:∀i:Fin M,1-t i*x≠0:=fun i=>Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)
  let B:Matrix (Fin D) (Fin D) ℂ:=Matrix.of (fun j k=>∑ i,w j i*y k i/(1-t i*x))
  have hRead:(∏ i:Fin M,(1-t i*x)) • B=x • H.map (evalRingHom x) := by
    ext j k
    change (∏ i:Fin M,(1-t i*x))*(∑ i,w j i*y k i/(1-t i*x))=
       x*(pairedRecipNumerator1550 t (w j) (y k)).eval x
    exact paired_recip_numerator_read1550 t (w j) (y k) (hY j k) x hden
  refine ⟨x,hx0,hden,?_⟩
  change B.det≠0
  intro hz
  have he:=congrArg Matrix.det hRead
  rw [Matrix.det_smul,Matrix.det_smul,hz,mul_zero] at he
  have hh:(H.map (evalRingHom x)).det≠0 := by
    change (evalRingHom x) H.det≠0 at hHd
    rwa [RingHom.map_det] at hHd
  exact (mul_ne_zero (pow_ne_zero _ hx0) hh) he.symm

#print axioms paired_recip_numerator_zero1550
#print axioms paired_recip_numerator_read1550
#print axioms paired_recip_predecessor_open1550
end
end RectangularH3.Four.V24
