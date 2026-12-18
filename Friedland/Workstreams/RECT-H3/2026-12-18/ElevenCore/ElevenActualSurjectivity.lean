import ElevenActualElimination

namespace RectangularH3.ElevenCore
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]

theorem actual_joint_surjective
    (typ : I → Fin 5) (x : ProductVariable I → ℂ)
    (F : ∀ t, Ambient (blockWidth (typ t)) →ₗ[ℂ] V t)
    (hF : ∀ t, Function.Surjective (F t))
    (S : ∀ t, Fin 6 → Submodule ℂ (V t))
    (hr : ∀ t (j : Fin (8*blockWidth (typ t)-blockHeight (typ t))),
      F t (pureCoordinates (fun u => coordX x t j.val u.val)
        (fun v => coordY x t j.val v.val)) = 0)
    (hs : ∀ t i v, F t (rowEmbedding (blockWidth (typ t)) i v) ∈ S t i)
    (hk : ∀ z : GlobalUnknown typ → ℂ, globalBlockOperator typ x z = 0 → z = 0) :
    Function.Surjective (actualJointDifferential
      (fun t => blockWidth (typ t))
      (fun t => 8*blockWidth (typ t)-blockHeight (typ t)) F
      (fun s j u => coordX x s j.val u.val)
      (fun s j v => coordY x s j.val v.val) S) := by
  classical
  let n := fun t => blockWidth (typ t)
  let r := fun t => 8*n t-blockHeight (typ t)
  let A := ∀ s, Fin (r s) → ∀ t, V t
  unfold actualJointDifferential
  apply joint_surjective_of_incidence_elimination
  · exact globalMarkedDifferential_surjective n r S
  · intro B γ ha
    let β : ∀ s, Fin (r s) → (∀ t, V t) →ₗ[ℂ] ℂ := fun s j =>
      { toFun := fun v => B (Pi.single s (Pi.single j v))
        map_add' := by
          intro v w
          rw [← map_add]
          congr 1
          funext t k
          by_cases ht : t = s
          · subst t
            by_cases hj : k = j <;> simp [Pi.single_apply, hj]
          · simp [Pi.single_eq_of_ne ht]
        map_smul' := by
          intro c v
          rw [← map_smul]
          congr 1
          funext t k
          by_cases ht : t = s
          · subst t
            by_cases hj : k = j <;> simp [Pi.single_apply, hj]
          · simp [Pi.single_eq_of_ne ht] }
    have split (v : A) : B v = ∑ s, ∑ j, β s j (v s j) := by
      have hv : (∑ s, ∑ j : Fin (r s), Pi.single s (Pi.single j (v s j))) = v := by
        funext t k
        simp [Pi.single_apply, Finset.sum_ite_eq']
      conv_lhs => rw [← hv]
      simp [β, map_sum]
    have hb := actual_incidence_elimination typ x F hF S hr hs hk β γ
      (fun d => by rw [← split]; exact ha d)
    ext v
    rw [split]
    simp [hb]

#print axioms actual_joint_surjective
end RectangularH3.ElevenCore
