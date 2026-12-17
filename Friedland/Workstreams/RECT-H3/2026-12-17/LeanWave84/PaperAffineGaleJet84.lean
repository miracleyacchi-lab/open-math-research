import PaperInitialKernelSection83

/-! No extra motion of the marked pair points is used: only the affine
coefficient matrix, split into its actual pivot and remaining rows. -/
namespace RectangularH3.Paper
open Matrix Module Polynomial
open scoped Polynomial
variable {K P F R J : Type*} [Field K] [Infinite K] [Fintype P] [DecidableEq P]
  [Fintype F] [Fintype R]

omit [Infinite K] [Fintype P] [DecidableEq P] [Fintype F] in
theorem affineMat_eval84 (A B : Matrix P F K) (t : K) :
    (affineMat83 A B).map (evalRingHom t)=A+t • B := by
  apply Matrix.ext
  intro i j
  change (evalRingHom t) (C (A i j) + (X : K[X]) * C (B i j)) = A i j + t * B i j
  rw [map_add,map_mul]
  change eval t (C (A i j)) + eval t (X : K[X]) * eval t (C (B i j)) = _
  rw [eval_C, eval_X, eval_C]

theorem affine_block_derivative84
    (A A' : Matrix P P K) (B B' : Matrix P F K)
    (C C' : Matrix R P K) (D D' : Matrix R F K)
    (hA : A.det ≠ 0)
    (hRank : ∀ t : K, finrank K (LinearMap.range
      (blockMap83 (A+t•A') (B+t•B') (C+t•C') (D+t•D'))) ≤ Fintype.card P)
    (fP : Matrix P J K) (fF : Matrix F J K)
    (hf : A*fP+B*fF=0) :
    ∃ (δP : Matrix P J K) (δF : Matrix F J K),
      A*δP+B*δF+(A'*fP+B'*fF)=0 ∧
        C*δP+D*δF+(C'*fP+D'*fF)=0 := by
  have h0A : (jet0Mat83 (affineMat83 A A')).det ≠ 0 := by
    rw [(affine_jets83 A A').1]; exact hA
  have h0 : jet0Mat83 (affineMat83 A A')*fP + jet0Mat83 (affineMat83 B B')*fF=0 := by
    simpa only [(affine_jets83 A A').1,(affine_jets83 B B').1] using hf
  have hrank (t : K) (_ : (affineMat83 A A').det.eval t ≠ 0) :
      finrank K (LinearMap.range (blockMap83
        ((affineMat83 A A').map (evalRingHom t)) ((affineMat83 B B').map (evalRingHom t))
        ((affineMat83 C C').map (evalRingHom t)) ((affineMat83 D D').map (evalRingHom t)))) ≤
      Fintype.card P := by
    rw [affineMat_eval84 A A' t,affineMat_eval84 B B' t,affineMat_eval84 C C' t,affineMat_eval84 D D' t]
    exact hRank t
  obtain ⟨p,q,hp,hq⟩ := initial_derivative_exists83
    (affineMat83 A A') (affineMat83 B B') (affineMat83 C C') (affineMat83 D D') h0A hrank fP fF h0
  rw [(affine_jets83 A A').1,(affine_jets83 A A').2,
      (affine_jets83 B B').1,(affine_jets83 B B').2] at hp
  rw [(affine_jets83 C C').1,(affine_jets83 C C').2,
      (affine_jets83 D D').1,(affine_jets83 D D').2] at hq
  exact ⟨p,q,by simpa only [add_left_comm,add_assoc,add_comm] using hp,
    by simpa only [add_left_comm,add_assoc,add_comm] using hq⟩

#print axioms affine_block_derivative84
end RectangularH3.Paper
