import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionScaledCoveredKernel

/-! A single characteristic transfer for a covered witness over
any field. This permits rational-function specializations in the
window and torus arguments, with no lifting of modular inverses. -/
namespace ResearchVerification.Friedland.SquareH2.CoveredFieldTransfer

open Matrix MvPolynomial LiteralParameterGlue
open scoped BigOperators

theorem transpose_surj {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) (h : Function.Injective A.mulVec) :
    Function.Surjective A.transpose.mulVec := by
  classical
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  let B := LinearMap.toMatrix' g
  have hBA : B*A=1 := by
    calc
      _ = LinearMap.toMatrix' (g.comp (Matrix.toLin' A)) := by
        simp only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',B]
      _ = _ := by rw [hg,LinearMap.toMatrix'_id]
  have H := congrArg Matrix.transpose hBA
  rw [Matrix.transpose_mul,Matrix.transpose_one] at H
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B.transpose,H⟩

theorem injective_of_transpose_surj {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) (h : Function.Surjective A.transpose.mulVec) :
    Function.Injective A.mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  have H := congrArg Matrix.transpose hB
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at H
  intro v w he
  have J := congrArg B.transpose.mulVec he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,H,Matrix.one_mulVec,Matrix.one_mulVec] at J
  exact J

noncomputable def symbolicZ (a q h k : ℕ) :
    Data (MvPolynomial (Param a q h k) ℤ) a q h k :=
  ofParams MvPolynomial.X

theorem evalZ {K : Type} [Field K] {a q h k : ℕ}
    (v : Param a q h k → K) :
    mapData (eval₂Hom (Int.castRingHom K) v) (symbolicZ a q h k)=ofParams v := by
  unfold symbolicZ ofParams mapData
  simp

theorem bounded_of_field {K : Type} [Field K] (a m q h k : ℕ)
    (ha : 2 ≤ a) (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (D : Data K a q h k) (H : Function.Injective (jointMatrix D).mulVec) :
    SquareWidthAnchors.BoundedSquare a m := by
  let M := (jointMatrix (symbolicZ a q h k)).transpose
  have evalM {L : Type} [Field L] (v : Param a q h k → L) :
      M.map (eval₂Hom (Int.castRingHom L) v)=(jointMatrix (ofParams v)).transpose := by
    change ((jointMatrix (symbolicZ a q h k)).transpose).map
        (eval₂Hom (Int.castRingHom L) v)=_
    have hJ := mapJoint (eval₂Hom (Int.castRingHom L) v) (symbolicZ a q h k)
    rw [evalZ] at hJ
    ext i j
    exact congrFun (congrFun hJ j) i
  have J : Function.Surjective
      (M.map (eval₂Hom (Int.castRingHom K) (toParams D))).mulVec := by
    rw [evalM,of_to]
    exact transpose_surj _ H
  obtain ⟨v,hv⟩ := FieldPolynomialTransfer.transfer_surjective M (toParams D) J
  rw [evalM] at hv
  exact bounded_of_local a m q h k ha hm hr (ofParams v)
    (injective_of_transpose_surj _ hv)

#print axioms transpose_surj
#print axioms injective_of_transpose_surj
#print axioms bounded_of_field
end ResearchVerification.Friedland.SquareH2.CoveredFieldTransfer
