import CoreFanFrozenBorderRead543

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial RectangularH3.Projective.MotionLift
noncomputable section
variable {a b c r : ℕ} {K : Type*} [Field K]

theorem frozen_word_stack_linear544
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) K)
    (T T' : Matrix (Fin a × Fin b) (Fin c) K)
    (W W' : Matrix (Fin a × Fin b) (Fin r) K) (d : K) :
    frozenWordStack542 P (d • T+T') (d • W+W') =
      d • frozenWordStack542 P T W+frozenWordStack542 P T' W' := by
  classical
  apply Matrix.ext
  rintro ⟨i,j⟩ (⟨k,s⟩|k)
  · by_cases hij : i=k
    · subst k
      have ht : (d • T+T').transpose*P i = d • (T.transpose*P i)+T'.transpose*P i := by
        rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul]
      cases j <;> cases s
      · simp only [frozenWordStack542,Matrix.of_apply,if_true,frozenWordBorder542,
          Matrix.fromBlocks_apply₁₁,Matrix.add_apply,Matrix.smul_apply,ht]
      · simp [frozenWordStack542,frozenWordBorder542]
      · rename_i j s
        cases j <;> cases s <;> simp [frozenWordStack542,frozenWordBorder542,Matrix.col]
      · simp only [frozenWordStack542,Matrix.of_apply,if_true,frozenWordBorder542,
          Matrix.fromBlocks_apply₂₂,Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,
          Matrix.transpose_apply,ht]
        ring
    · simp [frozenWordStack542,hij]
  · simp [frozenWordStack542]

theorem frozen_word_stack_param544
    (P : Fin r → Matrix (Fin a × Fin b) (PairArm300 a b) K)
    (T : Matrix (Fin a × Fin b) (Fin c) K[X]) (W : Matrix (Fin a × Fin b) (Fin r) K[X])
    (t : K) :
    atParam (frozenWordStack542 (fun i => (P i).map Polynomial.C) T W) t =
      frozenWordStack542 P (atParam T t) (atParam W t) := by
  classical
  have hT (i : Fin r) :
      atParam (T.transpose*(P i).map Polynomial.C) t=(atParam T t).transpose*P i := by
    rw [atParam_mul,atParam_const]
    rfl
  apply Matrix.ext
  rintro ⟨i,j⟩ (⟨k,s⟩|k)
  · by_cases hij : i=k
    · subst k
      cases j <;> cases s
      · simpa only [frozenWordStack542,Matrix.of_apply,atParam,Matrix.map_apply,if_true,
          frozenWordBorder542,Matrix.fromBlocks_apply₁₁] using congrFun (congrFun (hT i) _) _
      · simp [frozenWordStack542,frozenWordBorder542,atParam]
      · rename_i j s
        cases j <;> cases s <;> simp [frozenWordStack542,frozenWordBorder542,atParam,Matrix.col]
      · rename_i j s
        have hh := congrFun (congrFun (hT i) s) j
        simp only [frozenWordStack542,Matrix.of_apply,atParam,Matrix.map_apply,if_true,
          frozenWordBorder542,Matrix.fromBlocks_apply₂₂,Matrix.neg_apply,
          Matrix.transpose_apply,map_neg]
        exact congrArg Neg.neg hh
    · simp [frozenWordStack542,atParam,hij]
  · simp [frozenWordStack542,atParam]

#print axioms frozen_word_stack_linear544
#print axioms frozen_word_stack_param544
end
end RectangularH3.FortyEight.SmallWide
