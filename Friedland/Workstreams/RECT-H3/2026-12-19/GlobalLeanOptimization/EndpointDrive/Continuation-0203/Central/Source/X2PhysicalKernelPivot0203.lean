import ContactOpen
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace RectangularH3.X2

open MvPolynomial

variable {R K N L σ : Type*} [CommRing R] [Field K]
variable [Fintype L] [DecidableEq L]

/-- Insert the actual labeled pivot columns of F_i into its full
owner-coordinate space; no replacement labels are chosen. -/
def actualPivotInsertion0203 (p : N ↪ L) : Matrix L N R :=
  Matrix.of (fun l i => if l=p i then 1 else 0)

theorem actual_pivot_insertion_readback0203 (F : Matrix N L R) (p : N ↪ L) :
    F * actualPivotInsertion0203 p = F.submatrix id p := by
  ext i j
  simp only [Matrix.mul_apply, actualPivotInsertion0203, Matrix.of_apply,
    Matrix.submatrix_apply,id_eq]
  rw [show (∑ l,F i l*(if l=p j then (1:R) else 0)) =
      ∑ l, if l=p j then F i l else (0:R) by
        apply Finset.sum_congr rfl
        intro l _
        split <;> simp]
  simp

variable [Fintype N] [DecidableEq N]

/-- Denominator-free exact projected frame for the original W_i=ker F_i:
keep every original coefficient label, cancel with actual pivot columns. -/
def physicalKernelNumerator0203 (F : Matrix N L R) (p : N ↪ L) : Matrix L L R :=
  let E : Matrix L N R := actualPivotInsertion0203 p
  let A := F*E
  A.det • (1 : Matrix L L R) - (E*A.adjugate)*F

theorem physical_kernel_columns_vanish0203 (F : Matrix N L R) (p : N ↪ L) :
    F * physicalKernelNumerator0203 F p=0 := by
  let E : Matrix L N R := actualPivotInsertion0203 p
  let A := F*E
  change F*(A.det • (1 : Matrix L L R) - (E*A.adjugate)*F)=0
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,
    ← Matrix.mul_assoc, show F*E=A from rfl, Matrix.mul_adjugate,
    Matrix.smul_mul,Matrix.one_mul,sub_self]

/-- The very same polynomial columns span the full native kernel
where this physical pivot is nonzero. This is not a same-rank surrogate. -/
theorem physical_kernel_numerator_range0203 (F : Matrix N L K) (p : N ↪ L)
    (hp : (F.submatrix id p).det≠0) :
    LinearMap.range (physicalKernelNumerator0203 F p).mulVecLin = LinearMap.ker F.mulVecLin := by
  let E : Matrix L N K := actualPivotInsertion0203 p
  let A := F*E
  have hd : A.det≠0 := by
    unfold A E
    rw [actual_pivot_insertion_readback0203]
    exact hp
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    change F.mulVec ((physicalKernelNumerator0203 F p).mulVec v)=0
    rw [Matrix.mulVec_mulVec,physical_kernel_columns_vanish0203,Matrix.zero_mulVec]
  · intro hu
    change F.mulVec u=0 at hu
    refine ⟨A.det⁻¹ • u,?_⟩
    change (A.det • (1 : Matrix L L K) - (E*A.adjugate)*F).mulVec (A.det⁻¹ • u)=u
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,mul_inv_cancel₀ hd,
      one_smul,← Matrix.mulVec_mulVec,Matrix.mulVec_smul,hu,smul_zero,Matrix.mulVec_zero,sub_zero]

theorem physical_kernel_numerator_eval0203
    (F : Matrix N L (MvPolynomial σ K)) (p : N ↪ L) (x : σ → K) :
    (physicalKernelNumerator0203 F p).map (eval x) =
      physicalKernelNumerator0203 (F.map (eval x)) p := by
  let ev := eval x
  have hE : (actualPivotInsertion0203 p : Matrix L N (MvPolynomial σ K)).map ev =
      (actualPivotInsertion0203 p : Matrix L N K) := by
    ext l j
    change ev (if l=p j then 1 else 0)=(if l=p j then 1 else 0)
    split <;> simp [ev]

  let E : Matrix L N (MvPolynomial σ K) := actualPivotInsertion0203 p
  let A : Matrix N N (MvPolynomial σ K) := F*E
  have m1 : (F*E).map ev=F.map ev*E.map ev := Matrix.map_mul (f:=ev)
  have m2 : (E*A.adjugate).map ev=E.map ev*A.adjugate.map ev := Matrix.map_mul (f:=ev)
  have m3 : ((E*A.adjugate)*F).map ev=(E*A.adjugate).map ev*F.map ev := Matrix.map_mul (f:=ev)
  have hm : A.adjugate.map ev=(A.map ev).adjugate := by
    exact RingHom.map_adjugate ev A
  have hd : ev A.det=(A.map ev).det := RingHom.map_det ev A
  have ho : (1 : Matrix L L (MvPolynomial σ K)).map ev=1 := by
    exact map_one (ev.mapMatrix : Matrix L L _ →+* Matrix L L _)
  change ((A.det • (1 : Matrix L L (MvPolynomial σ K))) - (E*A.adjugate)*F).map ev = _
  rw [Matrix.map_sub _ (map_sub ev),Matrix.map_smul' _ _ _ (map_mul ev),ho,m3,m2,hm,hd]
  change ((F*E).map ev).det • (1 : Matrix L L K) -
      (E.map ev*((F*E).map ev).adjugate)*F.map ev = _
  rw [m1,show E.map ev = actualPivotInsertion0203 p from hE]
  rfl

#print axioms actual_pivot_insertion_readback0203
#print axioms physical_kernel_columns_vanish0203
#print axioms physical_kernel_numerator_range0203
#print axioms physical_kernel_numerator_eval0203

end RectangularH3.X2
