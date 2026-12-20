import SharedSpineFixedPActualPencil
import SharedSpineFixedPFamilyTransport
import SharedSpineFixedPLiteralDirectness

namespace RectangularH3.SharedSpine
open LinearMap Module

/-- Actual last-coordinate separation, preserving the order of every
original shift block's core coordinates. -/
noncomputable def batchCoreSplit {K D : Type} [Field K] (n : D → ℕ) :
    BatchCoreOutput K n ≃ₗ[K] (BatchCoreInput K n × (D → K)) where
  toFun b := (fun g j => b g j.castSucc, fun g => b g (Fin.last (n g+1)))
  invFun p g := Fin.snoc (p.1 g) (p.2 g)
  left_inv := by intro b; funext g j; exact Fin.lastCases (by simp) (fun i => by simp) j
  right_inv := by intro p; apply Prod.ext <;> funext g <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem batchCoreSplit_F0 {K D : Type} [Field K] (n : D → ℕ)
    (v : BatchCoreInput K n) :
    batchCoreSplit n (batchCoreF0 n v) = (v, (0 : D → K)) := by
  classical
  have h (g : D) : blockF0 (n g) (v g) = Fin.snoc (v g) 0 := by
    let F : (Fin (n g+1) → K) →ₗ[K] Fin (n g+2) → K :=
      { toFun := fun u => Fin.snoc u 0
        map_add' := by
          intro u w
          funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        map_smul' := by
          intro a u
          funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp }
    have hF : blockF0 (n g) = F := by
      apply LinearMap.pi_ext
      intro j a
      funext j'
      simp only [blockF0, Fintype.linearCombination_apply_single]
      change (a • Pi.single j.castSucc 1 : Fin (n g+2) → K) j' =
        Fin.snoc (α := fun _ => K) (Pi.single j a) 0 j'
      refine Fin.lastCases ?_ (fun i => ?_) j' <;> simp [Pi.single_apply]
    exact LinearMap.congr_fun hF (v g)
  apply Prod.ext
  · funext g j
    change blockF0 (n g) (v g) j.castSucc = v g j
    rw [h]
    simp
  · funext g
    change blockF0 (n g) (v g) (Fin.last (n g+1)) = 0
    rw [h]
    simp


/-- The actual rectangular reference, with the prescribed same P, has all
pencil domain ranks and projected entire-annihilator directness. -/
theorem fixedP_actual_shift_reference {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {t : ℕ} (n : D → ℕ) (lam : Fin t → K)
    (hlam : Function.Injective lam) (hlen : ∀ g, t ≤ n g+1)
    (P : BatchCoreInput K n →ₗ[K] D → K) (hP : Function.Surjective P) :
    ∃ A : BatchCoreInput K n →ₗ[K] BatchCoreInput K n,
      (∀ i, Function.Injective (fun v => (A v - lam i • v,P v))) ∧
      (∀ (z : Fin t → Dual K (BatchCoreInput K n)) (θ : Fin t → Dual K (D → K)),
        (∀ i v, z i (A v - lam i • v) + θ i (P v) = 0) →
        (∑ i, z i) = 0 → z = 0 ∧ θ = 0) := by
  classical
  let F := (batchCoreSplit (K := K) n).toLinearMap.comp (batchCoreFp n)
  let A₀ := (LinearMap.fst K _ _).comp F
  let P₀ := (LinearMap.snd K _ _).comp F
  have hF (x : BatchCoreInput K n) : batchCoreSplit n (batchCoreFp n x) = (A₀ x,P₀ x) := rfl
  have hP₀ : Function.Surjective P₀ := by
    intro y
    refine ⟨fun g => Pi.single (Fin.last (n g)) (y g), ?_⟩
    funext g
    change (blockFp (n g) (Pi.single (Fin.last (n g)) (y g))) (Fin.last (n g+1)) = y g
    simp [blockFp, Fintype.linearCombination_apply_single]
  have hp (i : Fin t) (v : BatchCoreInput K n) :
      batchCoreSplit n (batchCoreFp n v - lam i • batchCoreF0 n v) =
        (A₀ v - lam i • v, P₀ v) := by
    simp [map_sub,map_smul,hF,batchCoreSplit_F0]
  apply fixedP_reference_transport_entire_family P₀ P hP₀ hP A₀ lam
  · intro i x y hxy
    change (A₀ x-lam i • x,P₀ x) = (A₀ y-lam i • y,P₀ y) at hxy
    rw [← hp i x, ← hp i y] at hxy
    have h := (batchCoreSplit n).injective hxy
    funext g
    exact shiftBlock_full_domain_rank (lam i) (congrFun h g)
  · intro z θ hEq hSum
    let φ (i : Fin t) := ((z i).coprod (θ i)).comp (batchCoreSplit n).toLinearMap
    have hAnn (i : Fin t) (v : BatchCoreInput K n) :
        φ i (batchCoreFp n v - lam i • batchCoreF0 n v) = 0 := by
      change ((z i).coprod (θ i)) (batchCoreSplit n (batchCoreFp n v - lam i • batchCoreF0 n v)) = 0
      rw [hp, LinearMap.coprod_apply]
      exact hEq i v
    have hs : ∑ i, (φ i).comp (batchCoreF0 n) = 0 := by
      apply LinearMap.ext
      intro v
      simp only [LinearMap.sum_apply, LinearMap.zero_apply, φ, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, batchCoreSplit_F0, LinearMap.coprod_apply, map_zero, add_zero]
      simpa only [LinearMap.sum_apply, LinearMap.zero_apply] using LinearMap.congr_fun hSum v
    have hz := batch_literal_projected_annihilators_direct n lam hlam hlen φ hAnn hs
    have hval (i : Fin t) (p : BatchCoreInput K n × (D → K)) :
        (z i).coprod (θ i) p = 0 := by
      have hh := LinearMap.congr_fun (congrFun hz i) ((batchCoreSplit n).symm p)
      simpa [φ] using hh
    constructor <;> funext i <;> apply LinearMap.ext <;> intro v
    · simpa using hval i (v,0)
    · simpa using hval i (0,v)

#print axioms fixedP_actual_shift_reference
end RectangularH3.SharedSpine
