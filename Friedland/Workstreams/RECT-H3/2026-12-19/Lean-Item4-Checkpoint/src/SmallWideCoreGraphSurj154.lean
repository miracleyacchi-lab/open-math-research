import SmallWideCoreGraphProject154

namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

/-- Exactly the compatible quotient velocities, with literal factor lifts. -/
def coreVelocities154 (D : Blocks149 n q R p) : Submodule ℂ (CoreArray154 n q p) where
  carrier := {Q | ∃ u v, coreVelocity152 D u v Q}
  zero_mem' := by
    exact ⟨0,0,by intro l d; simp⟩
  add_mem' := by
    rintro Q₁ Q₂ ⟨u₁,v₁,h₁⟩ ⟨u₂,v₂,h₂⟩
    refine ⟨u₁+u₂,v₁+v₂,?_⟩
    intro l d
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    specialize h₁ l d
    specialize h₂ l d
    rw [h₁,h₂]
    abel
  smul_mem' := by
    rintro c Q ⟨u,v,h⟩
    refine ⟨c • u,c • v,?_⟩
    intro l d
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ (x y : ℂ), x * (c * y) = c * (x*y) from by intro x y; ring,
      mul_assoc, ← Finset.mul_sum, h l d]
    ring

def graphDifferential154 (D : Blocks149 n q R p)
    (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ)) :
    coreVelocities154 D →ₗ[ℂ] LinearMap.range (graphProject154 (n := n) P) :=
  (graphProject154 P).rangeRestrict.comp (coreVelocities154 D).subtype

/-- Vanishing of every literal ordered system forces surjectivity onto
the selected local-graph tangent parameters. The common range is the
projected array space, not an ambient unprojected matrix space. -/
theorem graph_differential_surjective154 (D : Blocks149 n q R p)
    (P : Fin p → (Out149 q → ℂ) →ₗ[ℂ] (Out149 q → ℂ))
    (hOff : ∀ i : Fin p, k ≤ i.val → P i = 0)
    (hKill : ∀ i : Fin p, i.val < k → ∀ j, P i (D.globalF i j) = 0)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hOrd : ∀ g h (B : Fin (R g) → Fin (q h) → ℂ), OrderedCotangent149 D k g h B → B = 0) :
    Function.Surjective (graphDifferential154 D P) := by
  classical
  let L := graphDifferential154 D P
  have hzero (c : Module.Dual ℂ (LinearMap.range (graphProject154 (n := n) P)))
      (hc : L.dualMap c = 0) : c = 0 := by
    let f := c.comp (graphProject154 P).rangeRestrict
    let T : CoreArray154 n q p := fun i u d => f (coreProbe154 i u d)
    obtain ⟨g,hg⟩ := c.exists_extend
    have hfg : f = g.comp (graphProject154 P) := by
      apply LinearMap.ext
      intro x
      exact (congrFun (congrArg DFunLike.coe hg) ((graphProject154 P).rangeRestrict x)).symm
    have hTg : T = fun i u d => g (graphProject154 P (coreProbe154 i u d)) := by
      simp [T,hfg]
    obtain ⟨ht0,ht1⟩ := graph_dual_rows154 D P hOff hKill g
    have hT : T = 0 := by
      apply core_no_cotangent152 D T hKer
      · simpa only [hTg] using ht0
      · simpa only [hTg] using ht1
      · exact core_velocity_lift152 D hRad
      · intro u v Q hQ
        let U : coreVelocities154 D := ⟨Q,⟨u,v,hQ⟩⟩
        have he := congrFun (congrArg DFunLike.coe hc) U
        change f Q = 0 at he
        rw [core_trace_of_dual154 f Q] at he
        exact he
      · exact hOrd
    have hf : f = 0 := by
      apply LinearMap.ext
      intro W
      change f W = 0
      rw [core_trace_of_dual154 f W]
      change coreTrace152 T W = 0
      simp [hT,coreTrace152]
    ext W
    obtain ⟨Z,hZ⟩ := W.property
    have hW : (graphProject154 P).rangeRestrict Z = W := Subtype.ext hZ
    have hh := congrFun (congrArg DFunLike.coe hf) Z
    change c ((graphProject154 P).rangeRestrict Z) = 0 at hh
    simpa only [hW, LinearMap.zero_apply] using hh
  apply LinearMap.dualMap_injective_iff.mp
  change Function.Injective L.dualMap
  intro c d h
  have hz : L.dualMap (c-d) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hzero _ hz)

#print axioms graph_differential_surjective154
end
end RectangularH3.FortyEight.SmallWide
