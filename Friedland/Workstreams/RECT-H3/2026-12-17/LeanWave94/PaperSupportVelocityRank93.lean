import PaperSupportPhysicalBlocks93

/-! The same allowed support motions can be recorded in all quotient
labels or in the pivot chart. Taking all labels does not increase rank
and taking the physical pivot does not lose rank. -/
namespace RectangularH3.Paper
open Matrix Module
open scoped Matrix
variable {K P R I W : Type} [Field K] [Fintype P] [DecidableEq P]
    [AddCommGroup W] [Module K W]

theorem support_label_recover93 (A : Matrix P I K) (p : P ↪ I)
    (h : (A.submatrix id p).det ≠ 0) (X : Matrix R P K) :
    (X*A).submatrix id p * (A.submatrix id p)⁻¹ = X := by
  have hProd : (X*A).submatrix id p = X * A.submatrix id p := by
    ext i j
    rfl
  rw [hProd,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (Ne.isUnit h),Matrix.mul_one]

omit [DecidableEq P] in
def support_expand93 (A : Matrix P I K) : Matrix R P K →ₗ[K] Matrix R I K where
  toFun X := X*A
  map_add' X Y := Matrix.add_mul X Y A
  map_smul' s X := Matrix.smul_mul s X A

theorem support_velocity_rank93 (A : Matrix P I K) (p : P ↪ I)
    (h : (A.submatrix id p).det ≠ 0) (J : W →ₗ[K] Matrix R P K) :
    finrank K (LinearMap.range ((support_expand93 (R:=R) A).comp J)) =
      finrank K (LinearMap.range J) := by
  let T := support_expand93 (R:=R) A
  have hi : Function.Injective T := by
    intro X Y he
    change X*A = Y*A at he
    rw [←support_label_recover93 A p h X, ←support_label_recover93 A p h Y,he]
  change finrank K (LinearMap.range (T.comp J)) = _
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective T hi _).finrank_eq.symm

#print axioms support_velocity_rank93
end RectangularH3.Paper
