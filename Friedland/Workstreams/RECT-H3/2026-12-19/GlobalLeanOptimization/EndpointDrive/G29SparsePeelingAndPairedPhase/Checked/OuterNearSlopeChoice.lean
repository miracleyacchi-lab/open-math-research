import OuterNearCollisionMinor

namespace RectangularH3.PaperOuter44.Receiver
open Matrix Filter Topology RectangularH3.Packet
noncomputable section
variable {I W L : Type*} [Fintype I] [Fintype W] [Fintype L]
  [DecidableEq I] [DecidableEq W]

/-- A finite raw list of affine slopes, no two identically equal, remains
injective for all sufficiently small nonzero parameters. -/
theorem near_affine_slopes_eventually (a d : L → ℂ)
    (h : ∀ i j, i≠j → a i≠a j ∨ d i≠d j) :
    ∀ᶠ ε in 𝓝[≠] (0:ℂ), Function.Injective (fun i => a i + d i*ε) := by
  classical
  have hh : ∀ i j : L, ∀ᶠ ε in 𝓝[≠] (0:ℂ),
      i≠j → a i+d i*ε ≠ a j+d j*ε := by
    intro i j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall fun _ hn => (hn hij).elim
    · by_cases ha : a i=a j
      · have hd := (h i j hij).resolve_left (not_not_intro ha)
        refine punctured_ne_zero.mono fun ε hε _ he => ?_
        rw [ha] at he
        exact hd (mul_right_cancel₀ hε (add_left_cancel he))
      · have ht (k : L) : Tendsto (fun ε : ℂ => a k+d k*ε) (𝓝[≠] 0) (𝓝 (a k)) := by
          simpa only [mul_zero,add_zero] using
            (tendsto_const_nhds (x:=a k)).add ((tendsto_const_nhds (x:=d k)).mul punctured_tendsto)
        exact (((ht i).sub (ht j)).eventually_ne (sub_ne_zero.mpr ha)).mono fun _ hv _ => sub_ne_zero.mp hv
  have hall := Filter.eventually_all.mpr
    (fun i : L => Filter.eventually_all.mpr (hh i))
  exact hall.mono fun ε he i j hab => Classical.byContradiction fun hn => he i j hn hab

/-- The pole-free raw slope list and the nonzero collision minor are
chosen at the same parameter, not at two independent specializations. -/
theorem near_collision_minor_with_actual_slopes (t : I → ℂ) (c : W → ℂ)
    (ht : Function.Injective t) (hc : ∀ w, c w≠0)
    (a d : L → ℂ) (h : ∀ i j, i≠j → a i≠a j ∨ d i≠d j) :
    ∃ ε : ℂ, ε≠0 ∧ Function.Injective (fun i => a i+d i*ε) ∧
      (collisionMinor t c ε).det≠0 := by
  let M := collisionScaled t c
  let one : Matrix (CollisionIndex I W) (CollisionIndex I W) ℂ := 1
  have h1 : Function.Injective one.mulVec := by
    intro v w h
    simpa [one] using h
  have hs : ∀ᶠ ε in 𝓝[≠] (0:ℂ), Function.Injective (M ε).mulVec :=
    RectangularH3.Packet.Bin.limit_inj M one (collisionScaled_tendsto t c ht hc) h1
  obtain ⟨ε,⟨hε,hraw⟩,hinj⟩ := ((punctured_ne_zero.and
      (near_affine_slopes_eventually a d h)).and hs).exists
  refine ⟨ε,hε,hraw,?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  apply hinj
  funext i
  have hi := congrFun he i
  change (collisionScaled t c ε).mulVec v i=(collisionScaled t c ε).mulVec w i
  simpa only [Matrix.mulVec_apply_eq_sum,collisionScaled,Matrix.of_apply,
    mul_assoc,←Finset.mul_sum] using congrArg (collisionScale c ε i * ·) hi

#print axioms near_collision_minor_with_actual_slopes
end
end RectangularH3.PaperOuter44.Receiver
