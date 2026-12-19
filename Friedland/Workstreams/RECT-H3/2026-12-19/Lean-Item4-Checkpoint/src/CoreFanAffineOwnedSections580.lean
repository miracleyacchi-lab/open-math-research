import CoreFanActualStack416
import CoreFanPhysicalSeedGerm413

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial Filter RectangularH3.Contact
open RectangularH3.Projective.MotionLift
open scoped Topology
noncomputable section

set_option maxHeartbeats 700000 in
/-- On an ordinary affine tangent direction of the original Gram chart,
extend each prescribed real outer/owned-intersection covector along
that same line. All extended sections use the same actual flagged kernel. -/
theorem actual_affine_owned_sections580 {a b c r : ℕ} {σ : Type*} [Fintype σ]
    (inc : Arm293 a b c r → σ) (word : Fiber293 a b c → MvPolynomial σ ℂ) :
    Generic (fun x : σ → ℂ =>
      ∀ (v : σ → ℂ) (z : Fin a × Fin b → ℂ),
      dotProductEquiv ℂ (Fin a × Fin b) z∈(extendedContact308 inc word x).dualAnnihilator →
      ∃ V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
        (atParam V 0).col ()=z ∧
        (∀ᶠ t in 𝓝 (0:ℂ), dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
          (extendedContact308 inc word (x+t • v)).dualAnnihilator) ∧
        (∀ i : Fin r, fixedPairMatrix364 (literalMarkOf294 (x ∘ inc)) i *ᵥ z=0 →
          ∃ W : Matrix (Fin a × Fin b) Unit (Polynomial ℂ),
            (atParam W 0).col ()=z ∧
            ∀ᶠ t in 𝓝 (0:ℂ),
              dotProductEquiv ℂ (Fin a × Fin b) ((atParam W t).col ())∈
                (extendedContact308 inc word (x+t • v)).dualAnnihilator ∧
              fixedPairMatrix364 (literalMarkOf294 ((x+t • v) ∘ inc)) i *ᵥ
                ((atParam W t).col ())=0)) := by
  classical
  obtain ⟨d,B,g,hg,hOpen⟩ := actual_flag_stack_arc416 inc word
  refine ⟨g,hg,?_⟩
  intro x hx v z hz
  let xv (t : ℂ) := x+t • v
  let m := literalMarkOf294 (x ∘ inc)
  let n := literalMarkOf294 (v ∘ inc)
  have h₀ : xv 0=x := by simp [xv]
  have hPack (t : ℂ) : xv t ∘ inc=literalMarkPack294 (affineMarks357 m n t) := by
    funext ⟨i,k⟩
    rcases k with k|(k|k) <;> rfl
  have hm : affineMarks357 m n 0=m := by cases m; simp [affineMarks357]
  have hBase := hOpen x hx
  have hz' : z∈ker (B.map (eval x)).mulVecLin := (hBase.1 z).mpr hz
  obtain ⟨N,e,he,hK,_,hExt,hPair⟩ :=
    hBase.2 m n xv (fun j => Polynomial.C (x j)+Polynomial.X*Polynomial.C (v j))
      (fun _ => 1) 1 h₀ (by simp) (by simp)
      (fun t _ j => by
        simp only [Polynomial.eval_one,one_mul,Polynomial.eval_add,Polynomial.eval_mul,
          Polynomial.eval_C,Polynomial.eval_X,xv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]) (fun t _ => hPack t)
  have heNear : ∀ᶠ t in 𝓝 (0:ℂ), e.eval t≠0 := by
    have hC : Continuous (fun t : ℂ => e.eval t) := by
      rw [show (fun t : ℂ => e.eval t) = fun t => e.sum (fun n a => a*t^n) from
        funext (fun t => Polynomial.eval_eq_sum)]
      unfold Polynomial.sum
      fun_prop
    exact hC.continuousAt.eventually_ne he
  have hgNear : ∀ᶠ t in 𝓝 (0:ℂ), eval (xv t) g≠0 := by
    obtain ⟨D,hD,_,_⟩ := fan_rational_record_strictJac303
      (1 : MvPolynomial σ ℂ) (fun _ : Unit => g) x (by simp)
    have hC : ContinuousAt (fun y : σ → ℂ => eval y g) x := by
      have hComp := (continuous_apply ()).continuousAt.comp hD.continuousAt
      simpa only [map_one,div_one,Function.comp_def] using hComp
    have hv : Continuous xv := continuous_const.add (continuous_id.smul continuous_const)
    have hp : ContinuousAt (fun t => eval (xv t) g) 0 :=
      hC.comp_of_eq hv.continuousAt h₀
    apply hp.eventually_ne
    rwa [h₀]
  have hSec (V : Matrix (Fin a × Fin b) Unit (Polynomial ℂ)) (hV : N*V=0) :
      ∀ᶠ t in 𝓝 (0:ℂ), dotProductEquiv ℂ (Fin a × Fin b) ((atParam V t).col ())∈
        (extendedContact308 inc word (xv t)).dualAnnihilator := by
    filter_upwards [heNear,hgNear] with t ht hgt
    apply ((hOpen _ hgt).1 _).mp
    rw [← hK t ht]
    apply LinearMap.mem_ker.mpr
    have hZ : atParam (N*V) t=0 := by rw [hV]; ext i j; exact map_zero (Polynomial.evalRingHom t)
    rw [atParam_mul] at hZ
    funext i
    exact congrFun (congrFun hZ i) ()
  obtain ⟨V,hV,hNV⟩ := hExt ⟨z,hz'⟩
  refine ⟨V,hV,hSec V hNV,fun i hi => ?_⟩
  obtain ⟨W,hW,hNW,hPW⟩ := hPair i ⟨z,hz'⟩ (by simpa only [hm] using hi)
  refine ⟨W,hW,?_⟩
  filter_upwards [hSec W hNW] with t ht
  refine ⟨ht,?_⟩
  have hZ : atParam (movingPairPoly376 m n i*W) t=0 := by
    rw [hPW]; ext i j; exact map_zero (Polynomial.evalRingHom t)
  rw [atParam_mul,moving_pair_eval376] at hZ
  have hM : literalMarkOf294 (xv t ∘ inc)=affineMarks357 m n t := by
    rw [hPack,literalMarkOf_pack294]
  change fixedPairMatrix364 (literalMarkOf294 (xv t ∘ inc)) i *ᵥ _=0
  rw [hM]
  funext j
  exact congrFun (congrFun hZ j) ()

#print axioms actual_affine_owned_sections580
end
end RectangularH3.FortyEight.SmallWide
