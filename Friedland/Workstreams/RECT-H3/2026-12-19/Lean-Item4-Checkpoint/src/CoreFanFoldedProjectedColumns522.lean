import CoreFanFoldedActualLocal513

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Module
noncomputable section

def foldedProjectedColumn522 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (i : Fin r) (U : Finset (Fin r)) :
    Matrix (PairArm300 a b) U (MvPolynomial σ ℂ) :=
  (((pairPoly300 i).map (rename inc)).transpose *
    Matrix.of fun p k => f (p,k)) *
    Matrix.of fun k j => X (inc (j.val,.inr (.inr k)))

theorem folded_projected_col_eval522 {a b c r : ℕ} {σ : Type*}
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) (U : Finset (Fin r)) (j : U) :
    ((foldedProjectedColumn522 inc f i U).map (eval x)).col j =
      let m := literalMarkOf294 (x ∘ inc)
      let T := slices293 (fun p => eval x (f p))
      (fixedPairMatrix364 m i*T) *ᵥ m.z j.val := by
  have hp : literalMarkPack294 (literalMarkOf294 (x ∘ inc))=x ∘ inc := by
    funext ⟨j,k⟩
    rcases k with k|(k|k) <;> rfl
  rw [foldedProjectedColumn522,Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map]
  have hX : ((pairPoly300 i).map (rename inc)).map (eval x) =
      literalPairMatrix362 (literalMarkOf294 (x ∘ inc)) i := by
    rw [literalPairMatrix362,hp]
    ext u v
    simp [eval_rename]
  rw [hX]
  funext k
  simp [Matrix.col,Matrix.mul_apply,Matrix.mulVec,dotProduct,literalPairMatrix362,fixedPairMatrix364,slices293,literalMarkOf294,Function.comp_apply]

#print axioms folded_projected_col_eval522
end
end RectangularH3.FortyEight.SmallWide
