import SharedSpineSchubertNormalAffineMatrix

namespace RectangularH3.SharedSpine
open Matrix MvPolynomial
variable {K D B : Type} [Field K] [DecidableEq B]
variable {b₀ k f d : ℕ}

def affineNormalDecodedN (x : NormalFrameAffineVars b₀ k f d D → K) :
    Matrix (ReserveY b₀ k) (ReserveY b₀ k) K :=
  fun i j => x (.inl (i,j))

def affineNormalDecodedH (x : NormalFrameAffineVars b₀ k f d D → K) :
    Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K :=
  fun i j l => x (.inr (.inl (i,j,l)))

def affineNormalDecodedTail (x : NormalFrameAffineVars b₀ k f d D → K) :
    Fin k → Matrix (Fin k) (Fin f) K :=
  fun i j l => x (.inr (.inr (i,j,l)))

/-- Read back the exact numerical physical frames directly from the selected
point of the existing normal polynomial chart. -/
theorem fullNormalAffinePolynomial_eval_at_original (hfd : f ≤ d) (batch : Fin k → B)
    (x : NormalFrameAffineVars b₀ k f d D → K) (i : Fin k)
    (j : ReserveY b₀ k ⊕ D) (l : Fin f) :
    eval x (fullNormalAffinePolynomial (K := K) (D := D) b₀ k f d hfd batch i j l) =
    fullNormalAffineFrame b₀ k f d hfd batch
      (affineNormalDecodedN x) (affineNormalDecodedH x) (affineNormalDecodedTail x) i j l := by
  classical
  cases j with
  | inl j =>
    simp only [fullNormalAffinePolynomial,fullNormalAffineFrame,Sum.elim_inl,mulVec,dotProduct,map_sum,
      map_mul,eval_X,affineNormalDecodedN,affineNormalDecodedH,affineNormalDecodedTail]
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    cases y with
    | inl y => simp
    | inr y => by_cases hy : batch i = batch y <;> simp [hy]
  | inr j =>
    simp [fullNormalAffinePolynomial,fullNormalAffineFrame,affineNormalDecodedH]

theorem actual_affine_readback_schubert_Q (hfd : f ≤ d) (batch : Fin k → B)
    (Q : MvPolynomial (Fin k × (ReserveY b₀ k ⊕ D) × Fin f) K)
    (x : NormalFrameAffineVars b₀ k f d D → K)
    (hQ : eval x (aeval (fun t => fullNormalAffinePolynomial (K := K) (D := D) b₀ k f d hfd batch
      t.1 t.2.1 t.2.2) Q) ≠ 0) :
    eval (fun t => fullNormalAffineFrame b₀ k f d hfd batch (affineNormalDecodedN x)
      (affineNormalDecodedH x) (affineNormalDecodedTail x) t.1 t.2.1 t.2.2) Q ≠ 0 := by
  change aeval x _ ≠ 0 at hQ
  rw [comp_aeval_apply] at hQ
  simpa only [aeval_eq_eval, fullNormalAffinePolynomial_eval_at_original] using hQ

#print axioms actual_affine_readback_schubert_Q
end RectangularH3.SharedSpine
