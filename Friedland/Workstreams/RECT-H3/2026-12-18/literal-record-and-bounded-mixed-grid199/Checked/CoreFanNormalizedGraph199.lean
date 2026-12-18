import SmallWideCoreActualArc156

/-! The actual private row columns are recovered from the chart by
one affine formula, with a verified invertible change of basis.
Proceeding by an arbitrary replacement of column vectors would
lose the joint quotient witness. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

noncomputable def coreNormalizedCols199
    (_D : Blocks149 n q R p) (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) (i : Fin p) :
    Matrix (Out149 q) (Col149 n) ℂ :=
  (L i * markedMatrix156 M i).det⁻¹ •
    (markedMatrix156 M i * (L i * markedMatrix156 M i).adjugate)

theorem core_normalized_left199
    (D : Blocks149 n q R p) (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) (i : Fin p)
    (hd : (L i * markedMatrix156 M i).det ≠ 0) :
    L i * coreNormalizedCols199 D L M i = 1 := by
  unfold coreNormalizedCols199
  rw [Matrix.mul_smul,← Matrix.mul_assoc,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ hd,one_smul]

theorem core_normalized_same_span199
    (D : Blocks149 n q R p) (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) (i : Fin p)
    (hd : (L i * markedMatrix156 M i).det ≠ 0) :
    LinearMap.range (coreNormalizedCols199 D L M i).mulVecLin =
      LinearMap.range (markedMatrix156 M i).mulVecLin := by
  classical
  let A := L i * markedMatrix156 M i
  let N := coreNormalizedCols199 D L M i
  have hNA : N * A = markedMatrix156 M i := by
    change (A.det⁻¹ • (markedMatrix156 M i * A.adjugate)) * A = _
    rw [Matrix.smul_mul,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
      smul_smul,inv_mul_cancel₀ hd,one_smul]
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨A.det⁻¹ • A.adjugate.mulVec w,?_⟩
    change (markedMatrix156 M i).mulVec (A.det⁻¹ • A.adjugate.mulVec w) = N.mulVec w
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec]
    exact (Matrix.smul_mulVec _ _ _).symm
  · rintro ⟨w,rfl⟩
    refine ⟨A.mulVec w,?_⟩
    change N.mulVec (A.mulVec w) = (markedMatrix156 M i).mulVec w
    rw [Matrix.mulVec_mulVec,hNA]

theorem core_normalized_affine199
    (D : Blocks149 n q R p) (L : Fin p → Matrix (Col149 n) (Out149 q) ℂ)
    (M : Matrix (Out149 q) (PairIndex156 n p) ℂ) (i : Fin p) (hi : i.val<k)
    (hd : (L i * markedMatrix156 M i).det ≠ 0) :
    coreNormalizedCols199 D L M i =
      markedMatrix156 (flatCore156 (seedCore156 D)) i +
        Matrix.of (fun d j => actualGraph156 D L k M i j d) := by
  classical
  let F0 := markedMatrix156 (flatCore156 (seedCore156 D)) i
  let N := coreNormalizedCols199 D L M i
  have hg : Matrix.of (fun d j => actualGraph156 D L k M i j d) =
      (1-F0*L i)*N := by
    change _ = markProjMatrix156 D L i * N
    unfold N coreNormalizedCols199
    rw [Matrix.mul_smul,← Matrix.mul_assoc]
    ext d j
    simp [actualGraph156,hi,div_eq_mul_inv,mul_comm]
  rw [hg,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,core_normalized_left199 D L M i hd,
    Matrix.mul_one]
  change N = F0 + (N - F0)
  abel

#print axioms core_normalized_same_span199
#print axioms core_normalized_affine199
end RectangularH3.FortyEight.SmallWide
