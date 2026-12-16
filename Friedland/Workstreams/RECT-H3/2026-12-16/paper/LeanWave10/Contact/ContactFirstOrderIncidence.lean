import ContactRankJet

namespace RectangularH3.Contact
open Polynomial
variable {K H I J : Type*} [Field K] [Fintype H] [Fintype J] [DecidableEq H]

noncomputable def pivotBorder (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (i : I) (j : J) : K[X] :=
  (Matrix.fromBlocks A (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
    (fun (_ : Unit) (_ : Unit) => D i j)).det

/-- Tangency to the actual pivot-bordered determinantal equations is
enough. Only values and first derivatives at t are required. -/
theorem tangent_rank_minors_kernel_lift (t : K) (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (D : Matrix I J K[X]) (hd : A.det.eval t ≠ 0)
    (hz : ∀ i j, (pivotBorder A B C D i j).eval t = 0)
    (hjet : ∀ i j, (pivotBorder A B C D i j).derivative.eval t = 0)
    (x : H ⊕ J → K) (hx : (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec x = 0) :
    ∃ y : H ⊕ J → K, (jetMatrix t (Matrix.fromBlocks A B C D)).mulVec x =
      (evalMatrix t (Matrix.fromBlocks A B C D)).mulVec y := by
  let d := A.det
  let E := A.adjugate
  have hA : A * E = d • 1 := Matrix.mul_adjugate A
  have hA' : E * A = d • 1 := Matrix.adjugate_mul A
  have hv : evalMatrix t (1 : Matrix H H K[X]) = 1 := by
    ext i j
    simp [Matrix.map_apply,Matrix.one_apply,apply_ite]
  have hEA := congrArg (evalMatrix t) hA'
  rw [evalMatrix_mul,evalMatrix_smul,hv] at hEA
  have hₗ : Function.Injective (evalMatrix t (stackRows A C)).mulVec := by
    intro v w he
    have he' : (evalMatrix t A).mulVec v = (evalMatrix t A).mulVec w := by
      funext i
      exact congrFun he (.inl i)
    have ht := congrArg (evalMatrix t E).mulVec he'
    rw [Matrix.mulVec_mulVec,hEA,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_mulVec,hEA,Matrix.smul_mulVec,Matrix.one_mulVec] at ht
    exact smul_right_injective _ hd ht
  have hᵣ : Function.Surjective (evalMatrix t (stackCols (d • (1 : Matrix H H K[X])) (E * B))).mulVec := by
    intro v
    refine ⟨Sum.elim (fun i => v i / d.eval t) (fun _ => 0),?_⟩
    have hEq : evalMatrix t (stackCols (d • (1 : Matrix H H K[X])) (E * B)) =
      stackCols (d.eval t • (1 : Matrix H H K)) (evalMatrix t (E * B)) := by
      ext i (j|j)
      · change evalMatrix t (d • (1 : Matrix H H K[X])) i j =
          (d.eval t • (1 : Matrix H H K)) i j
        rw [evalMatrix_smul,hv]
      · rfl
    rw [hEq]
    funext i
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,stackCols,Sum.elim_inl,
      Sum.elim_inr,mul_zero,Finset.sum_const_zero,add_zero]
    have hs := congrFun (Matrix.smul_mulVec (d.eval t) (1 : Matrix H H K)
      (fun j => v j / d.eval t)) i
    simp only [Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul] at hs
    exact hs.trans (by rw [mul_comm,div_mul_cancel₀ _ hd])
  let G : Matrix I J K[X] := d • D - C * (E * B)
  let ERR : Matrix (H ⊕ I) (H ⊕ J) K[X] := Matrix.fromBlocks 0 0 0 G
  have ha : A.det ≠ 0 := by
    intro h
    exact hd (by rw [h,eval_zero])
  have hg (i : I) (j : J) : pivotBorder A B C D i j = G i j :=
    bordered_det_entries A B C D ha i j
  have hE₀ : evalMatrix t ERR = 0 := by
    ext (i|i) (j|j) <;> simp [ERR, Matrix.map_apply, ← hg, hz]
  have hE₁ : jetMatrix t ERR = 0 := by
    ext (i|i) (j|j) <;> simp [ERR, Matrix.map_apply, ← hg, hjet]
  have hM : d • Matrix.fromBlocks A B C D =
      stackRows A C * stackCols (d • (1 : Matrix H H K[X])) (E * B) + ERR := by
    have he : stackRows A C * stackCols (d • (1 : Matrix H H K[X])) (E * B) =
      Matrix.fromBlocks (A * (d • (1 : Matrix H H K[X]))) (A * (E * B))
        (C * (d • (1 : Matrix H H K[X]))) (C * (E * B)) := by
      ext (i|i) (j|j) <;> rfl
    rw [he,← Matrix.mul_assoc A E B,hA,Matrix.fromBlocks_smul]
    ext (i|i) (j|j) <;> simp [ERR,G,Matrix.mul_smul,Matrix.smul_mul]
  exact kernel_lift_of_vanishing_residual_jet t _ ERR d _ _ hd hM hE₀ hE₁ hₗ hᵣ x hx

#print axioms tangent_rank_minors_kernel_lift
end RectangularH3.Contact
