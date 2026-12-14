import Compression
namespace ResearchVerification.Friedland.RectH2.LeftRankOpen
open Matrix MvPolynomial
noncomputable section
variable {N O B L P : Type}
  [Fintype N] [Fintype O] [Fintype B] [Fintype L]
  [DecidableEq N] [DecidableEq B] [DecidableEq L]

/- An already fitted projection S needs no correction at the sample.
Its rank suffices for the Zariski-open conclusion. -/
set_option maxHeartbeats 1000000 in
theorem fitted_open
    (E : Matrix N N (MvPolynomial P ℂ))
    (S : Matrix O N (MvPolynomial P ℂ))
    (J : Matrix O L (MvPolynomial P ℂ))
    (T : Matrix L O (MvPolynomial P ℂ))
    (H : Matrix B N (MvPolynomial P ℂ))
    (W : Matrix N B (MvPolynomial P ℂ))
    (M : Matrix L B (MvPolynomial P ℂ))
    (hTJ : T*J=1) (z : N → ℂ) (x₀ : P → ℂ)
    (V₀ : Matrix N N ℂ) (hV₀ : V₀*E.map (eval x₀)=1)
    (hk₀ : eval x₀ (H*W).det≠0)
    (hm : (T*S*W).map (eval x₀)=eval x₀ E.det • M.map (eval x₀))
    (hr : (FiniteDeformation.stack (S.map (eval x₀)*V₀)
      (S.map (eval x₀)*V₀*diagonal z)).rank=2*Fintype.card O) :
    ∃ Q:MvPolynomial P ℂ,Q≠0 ∧ ∀ x:P→ℂ,eval x Q≠0 →
      ∃ V:Matrix N N ℂ, ∃ F:Matrix O N ℂ,
        V*E.map (eval x)=1 ∧
        T.map (eval x)*F*W.map (eval x)=eval x E.det • M.map (eval x) ∧
        (∀ o n, (∀ l,J o l=0) ∨ (∀ b,H b n=0) →
          F o n=eval x (S o n)) ∧
        (FiniteDeformation.stack (F*V) (F*V*diagonal z)).rank=
          2*Fintype.card O := by
  classical
  have he₀ : eval x₀ E.det ≠ 0 := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact Matrix.det_ne_zero_of_left_inverse hV₀
  apply exists_prescribed_rank_open E S J T H W M hTJ z x₀ he₀ hk₀
  let F := repairNumerator S J T H W M E.det
  let k := eval x₀ (H*W).det
  have hz : (E.det • M-T*S*W).map (eval x₀)=0 := by
    ext i j
    have ht := congrArg (fun X : Matrix L B ℂ => X i j) hm
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] at ht
    simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,
      ht,sub_self,Matrix.zero_apply]
  have hf : F.map (eval x₀)=k • S.map (eval x₀) := by
    unfold F repairNumerator
    rw [Matrix.map_add _ (map_add (eval x₀)),Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,hz,Matrix.zero_mul,
      Matrix.mul_zero,Matrix.zero_mul,add_zero]
    ext i j
    simp [k,Matrix.map_apply]
  have hs : FiniteDeformation.stack (k • (S.map (eval x₀)*V₀))
      (k • (S.map (eval x₀)*V₀*diagonal z)) =
      k • FiniteDeformation.stack (S.map (eval x₀)*V₀)
        (S.map (eval x₀)*V₀*diagonal z) := by
    ext i j
    cases i <;> rfl
  rw [eval_prescribedStackPoly E F z x₀ V₀ hV₀,hf,Matrix.smul_mul,Matrix.smul_mul,hs,
    smul_smul,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero he₀ hk₀)),hr]
end
end ResearchVerification.Friedland.RectH2.LeftRankOpen
