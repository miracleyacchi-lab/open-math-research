import CoreFanContactExtended308

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap
open scoped Matrix BigOperators
noncomputable section
variable {a b c r : ℕ} {σ : Type*}

def fanWeightedFirstRadial429 (m : Mark293 a b c r) (i : Fin r) :
    Col302 a b c → ℂ := Sum.elim (Sum.elim (m.x i) 0) 0
def fanWeightedSecondRadial429 (m : Mark293 a b c r) (i : Fin r) :
    Col302 a b c → ℂ := Sum.elim (Sum.elim 0 (m.y i)) 0

theorem fan_weighted_border_radials429
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (z : σ → ℂ) (i : Fin r)
    (hf : literalJac293 (literalMarkOf294 (z ∘ e)) *ᵥ (fun p => eval z (f p))=0) :
    let m := literalMarkOf294 (z ∘ e)
    let B := (extendedBorder308 e f i).map (eval z)
    B *ᵥ fanWeightedFirstRadial429 m i=0 ∧ B *ᵥ fanWeightedSecondRadial429 m i=0 := by
  classical
  dsimp only
  rw [extendedBorder_eval308]
  let m := literalMarkOf294 (z ∘ e)
  let F := fun p => eval z (f p)
  have hThird (k : Fin c) : ∑ p : Fin a × Fin b, F (p,k) * (m.x i p.1*m.y i p.2)=0 := by
    have h := congrFun hf (i,.inr (.inr k))
    simpa [literalJac293,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,m,mul_comm] using h
  have hFirst (j : Fin a) : ∑ k : Fin b, (∑ l : Fin c, F ((j,k),l)*m.z i l)*m.y i k=0 := by
    have h := congrFun hf (i,.inl j)
    simp [literalJac293,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,m,F] at h ⊢
    simpa [Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using h
  have hSecond (k : Fin b) : ∑ j : Fin a, (∑ l : Fin c, F ((j,k),l)*m.z i l)*m.x i j=0 := by
    have h := congrFun hf (i,.inr (.inl k))
    simp [literalJac293,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,m,F] at h ⊢
    simpa [Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using h
  let X : PairArm300 a b → ℂ := Sum.elim (m.x i) 0
  let Y : PairArm300 a b → ℂ := Sum.elim 0 (m.y i)
  have hD (u : PairArm300 a b → ℂ)
      (hu : ((pairPoly300 (c:=c) i).map (eval (z ∘ e)))*ᵥ u=literalRadial302 (z ∘ e) i) :
      ((contactTests300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ u=0 := by
    rw [contactTests300,Matrix.map_mul,← Matrix.mulVec_mulVec,hu]
    funext k
    simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,literalRadial302,m] using hThird k
  have hDX : ((contactTests300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ X=0 := by
    apply hD
    funext p
    rw [pair_tangent_eval300]
    simp [X,literalRadial302,m]
  have hDY : ((contactTests300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ Y=0 := by
    apply hD
    funext p
    rw [pair_tangent_eval300]
    simp [Y,literalRadial302,m]
  have hHX : ((hessianPoly300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ X=0 := by
    funext j
    rcases j with j | j
    · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hessianPoly300,Matrix.map_apply,X]
    · simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hessianPoly300,Matrix.map_apply,X,m,F,literalMarkOf294] using hSecond j
  have hHY : ((hessianPoly300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ Y=0 := by
    funext j
    rcases j with j | j
    · simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hessianPoly300,Matrix.map_apply,Y,m,F,literalMarkOf294] using hFirst j
    · simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hessianPoly300,Matrix.map_apply,Y]
  change (literalBorder300 i (fun p => C (F p))).map (eval (z ∘ e))*ᵥ Sum.elim X 0=0 ∧
    (literalBorder300 i (fun p => C (F p))).map (eval (z ∘ e))*ᵥ Sum.elim Y 0=0
  rw [literal_border_eval300]
  constructor
  · rw [Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl k => simpa [Function.comp_def] using congrFun hDX k
    | inr k =>
      change (((hessianPoly300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ X) k +
        ((-((contactTests300 i (fun p => C (F p))).map (eval (z ∘ e))).transpose)*ᵥ (0 : Fin c → ℂ)) k=0
      simp [hHX]
  · rw [Matrix.fromBlocks_mulVec]
    funext j
    cases j with
    | inl k => simpa [Function.comp_def] using congrFun hDY k
    | inr k =>
      change (((hessianPoly300 i (fun p => C (F p))).map (eval (z ∘ e)))*ᵥ Y) k +
        ((-((contactTests300 i (fun p => C (F p))).map (eval (z ∘ e))).transpose)*ᵥ (0 : Fin c → ℂ)) k=0
      simp [hHY]

#print axioms fan_weighted_border_radials429
end
end RectangularH3.FortyEight.SmallWide
