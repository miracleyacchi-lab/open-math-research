import CyclicPhysicalRaw2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped BigOperators

/-- Columns of the native cofactor frame are the images of its true
free coordinates.  This map changes no original Y or Z labels. -/
noncomputable def cofactorOwnLinear0005 {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
    [DecidableEq E] [DecidableEq I]
    (A : Matrix (E⊕I) (E⊕I) ℂ) (B : Matrix (E⊕I) J ℂ) :
    (J → ℂ) →ₗ[ℂ] (I⊕J → ℂ) :=
  let T := A.adjugate.mulVecLin.comp B.mulVecLin
  { toFun := cofactorOwn2320 A B
    map_add' := by
      intro x y
      funext a
      rcases a with a|a
      · change -(T (x+y) (.inr a)) = -(T x (.inr a)) + -(T y (.inr a))
        rw [map_add, Pi.add_apply, neg_add]
      · change A.det * (x a+y a) = A.det * x a+A.det*y a
        exact mul_add _ _ _
    map_smul' := by
      intro c x
      funext a
      rcases a with a|a
      · change -(T (c • x) (.inr a)) = c * -(T x (.inr a))
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_neg]
      · change A.det * (c*x a) = c*(A.det*x a)
        rw [← mul_assoc, mul_comm A.det c, mul_assoc] }

theorem native_weight_sum0005 (Y : Fin 608 → Fin 47 → ℂ) (i : Fin 25)
    (w : JIdx2320 i → ℂ) (j : Fin (M i.val)) :
    nativeWeight2320 Y i w j =
      ∑ s, w s * nativeWeight2320 Y i (Pi.single s 1) j := by
  let T := cofactorOwnLinear0005 (nativePivot2320 Y i) (yiFreeMatrix2320 Y i)
  have h : ∑ s : JIdx2320 i, w s • Pi.single s (1 : ℂ) = w := by
    funext a
    simp [Pi.single_apply, Pi.smul_apply, Finset.sum_ite_eq', mul_ite]
  have hv := congrArg T h
  rw [map_sum] at hv
  have hs := congrFun hv ((ownSplit2320 i).symm j)
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  exact hs.symm

#print axioms native_weight_sum0005
end RectangularH3.G29OneTarget
