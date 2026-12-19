import CoreFanRationalStack415
import CoreFanWeightedStackSplit391
import CoreFanMixedMovingDerivative376

/-! Obtain the polynomial outer kernel and all original labelled
pair-kernel sections on the SAME generic physical Gram chart. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact
open RectangularH3.Projective.MotionLift
noncomputable section

theorem actual_flag_stack_arc416 {a b c r : ℕ} {σ : Type*}
    (letMark : Arm293 a b c r → σ)
    (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    ∃ d, ∃ B : Matrix (Fin d) (Fin a × Fin b) (MvPolynomial σ ℂ),
      Generic (fun x₀ : σ → ℂ =>
        (∀ z : Fin a × Fin b → ℂ,
          z∈ker (B.map (eval x₀)).mulVecLin ↔
            dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 letMark word x₀).dualAnnihilator) ∧
        ∀ (m v : Mark293 a b c r) (x : ℂ → σ → ℂ)
          (p q : σ → Polynomial ℂ) (e : Polynomial ℂ),
          x 0=x₀ → e.eval 0≠0 → (∀ j, (q j).eval 0≠0) →
          (∀ t, e.eval t≠0 → ∀ j, (q j).eval t*x t j=(p j).eval t) →
          (∀ t, e.eval t≠0 → x t ∘ letMark=literalMarkPack294 (affineMarks357 m v t)) →
          let Z := ker (B.map (eval x₀)).mulVecLin
          ∃ (N : Matrix (Fin d) (Fin a × Fin b) (Polynomial ℂ)) (g : Polynomial ℂ),
            g.eval 0≠0 ∧
            (∀ t, g.eval t≠0 → ker (atParam N t).mulVecLin=ker (B.map (eval (x t))).mulVecLin) ∧
            ker (atParam N 0).mulVecLin=Z ∧
            (∀ z : Z, ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
              (atParam V 0).col ()=z.val ∧ N*V=0) ∧
            ∀ (i : Fin r) (z : Z),
              (fixedPairMatrix364 (affineMarks357 m v 0) i) *ᵥ z.val=0 →
              ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
                (atParam V 0).col ()=z.val ∧ N*V=0 ∧ movingPairPoly376 m v i*V=0) := by
  classical
  obtain ⟨d,B,hFlag⟩ := fan_weighted_flag_matrix382 letMark word
  let P (i : Fin r) := (extendedPair308 letMark i).transpose
  obtain ⟨n,hB,hOpen⟩ := fan_global_rank_open306 B
  choose nP hP hPOpen using fun i : Fin r => fan_global_rank_open306 (B.fromRows (P i))
  refine ⟨d,B,(hFlag.and (hOpen.and (generic_forall hPOpen))).mono ?_⟩
  intro x₀ hx
  refine ⟨fun z => hx.1.1 z,?_⟩
  intro m v x p q e h0 he hq hCoord hMarks
  have hA (t : ℂ) (_ : e.eval t≠0) :
      (B.map (eval (x t))).rank≤(B.map (eval (x 0))).rank := by rw [h0,hx.2.1]; exact hB _
  have hStack (i : Fin r) (t : ℂ) (_ : e.eval t≠0) :
      ((B.fromRows (P i)).map (eval (x t))).rank≤((B.fromRows (P i)).map (eval (x 0))).rank := by
    rw [h0,hx.2.2 i]
    exact hP i _
  have hPair (t : ℂ) (ht : e.eval t≠0) (i : Fin r) :
      atParam (movingPairPoly376 m v i) t=(P i).map (eval (x t)) := by
    rw [moving_pair_eval376]
    change _ = ((extendedPair308 letMark i).transpose).map (eval (x t))
    rw [Matrix.transpose_map,extendedPair_eval308,hMarks t ht]
    rfl
  obtain ⟨N,g,dN,hg,hK,hN,hExt,hS,hJet⟩ :=
    rational_stack_sections415 B P (movingPairPoly376 m v) x p q e he hq hCoord hPair hA hStack
  rw [h0] at hN hExt
  refine ⟨N,g,hg,hK,hN,hExt,?_⟩
  intro i z hz
  apply hS i z.val
  rw [h0]
  have ht : (P i).map (eval x₀) *ᵥ z.val=0 := by
    have hMat := hPair 0 he i
    rw [h0,moving_pair_eval376] at hMat
    rw [← hMat]
    exact hz
  have hBz : B.map (eval x₀) *ᵥ z.val=0 := LinearMap.mem_ker.mp z.property
  apply LinearMap.mem_ker.mpr
  funext k
  rcases k with k | k
  · exact congrFun hBz k
  · exact congrFun ht k

#print axioms actual_flag_stack_arc416
end
end RectangularH3.FortyEight.SmallWide
