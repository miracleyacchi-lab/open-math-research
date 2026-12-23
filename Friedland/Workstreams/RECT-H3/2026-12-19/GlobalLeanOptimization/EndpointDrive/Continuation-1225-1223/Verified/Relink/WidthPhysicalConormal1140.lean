import WidthTangentLift1140
namespace RectangularH3.WidthStep
open Matrix
open scoped BigOperators
variable {A B C E : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Fintype E] in
theorem transpose_first1140 (x : E→A→ℂ) (y : E→B→ℂ) (z : E→C→ℂ)
    (Q : Ten A B C→ℂ) (e : E) (i : A) :
    ((tangent1140 x y z)ᵀ).mulVec Q (e,.inl i) =
      ∑ j, ∑ k, y e j*z e k*Q (i,j,k) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type,tangent1140]
  calc
    _ = ∑ q : A, if i=q then ∑ j, ∑ k, y e j*z e k*Q (q,j,k) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : i=q <;> simp [h]
    _ = _ := by simp

omit [Fintype E] in
theorem transpose_second1140 (x : E→A→ℂ) (y : E→B→ℂ) (z : E→C→ℂ)
    (Q : Ten A B C→ℂ) (e : E) (j : B) :
    ((tangent1140 x y z)ᵀ).mulVec Q (e,.inr (.inl j)) =
      ∑ i, ∑ k, x e i*z e k*Q (i,j,k) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type,tangent1140]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ q : B, if j=q then ∑ k, x e i*z e k*Q (i,q,k) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : j=q <;> simp [h]
    _ = _ := by simp

omit [Fintype E] in
theorem transpose_third1140 (x : E→A→ℂ) (y : E→B→ℂ) (z : E→C→ℂ)
    (Q : Ten A B C→ℂ) (e : E) (k : C) :
    ((tangent1140 x y z)ᵀ).mulVec Q (e,.inr (.inr k)) =
      ∑ i, ∑ j, x e i*y e j*Q (i,j,k) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type,tangent1140]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ q : C, if k=q then x e i*y e j*Q (i,j,q) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : k=q <;> simp [h]
    _ = _ := by simp

def extendStress1140 (Q : NewTen A B C→ℂ) : Ten A (Plus B) (Plus C)→ℂ
  | (i,.inl j,.inr k) => Q (i,.inl (j,k))
  | (i,.inr j,.inl k) => Q (i,.inr (.inl (j,k)))
  | (i,.inr j,.inr k) => Q (i,.inr (.inr (j,k)))
  | (_, .inl _, .inl _) => 0

omit [Fintype E] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem extendStress_transpose1140
    (M : Matrix (Ten A (Plus B) (Plus C)) (AllArms E A B C) ℂ)
    (Q : NewTen A B C→ℂ) :
    Mᵀ.mulVec (extendStress1140 Q) =
      ((M.submatrix newTenEmbed1140 id)ᵀ).mulVec Q := by
  funext q
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,extendStress1140,newTenEmbed1140,mul_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_add_distrib]

#print axioms transpose_first1140
#print axioms transpose_second1140
#print axioms transpose_third1140
#print axioms extendStress_transpose1140
end RectangularH3.WidthStep
