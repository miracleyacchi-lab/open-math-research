import SharedSpineFirstBatchChangedEntire
import SharedSpineShiftBlockFixedFirstRows
import SharedSpineNormalAffineGenuineSchubertRelink1159

namespace RectangularH3.SharedSpine
open Module LinearMap
variable {K B D : Type} [Field K] [Fintype D] [DecidableEq D]
variable {b₀ k f d : ℕ}

theorem actual_first_Q_columns_entire
    (batch : Fin k → B) (first : B) (i : {j : Fin k // batch j = first})
    (n : D → ℕ) (e : (Fin b₀ → K) ≃ₗ[K] BatchCoreInput K n)
    (ed : Fin d ≃ D) (ξ η : ∀ g, Fin (n g+1) → K)
    (lam : {j : Fin k // batch j = first} → K)
    (E : Dual K (Fin b₀ → K) ≃ₗ[K] Dual K (Fin b₀ → K))
    (C : Dual K (Fin b₀ → K) →ₗ[K] Dual K (D → K))
    (x : NormalFrameAffineVars b₀ k f d D → K)
    (hx : ∀ t : FirstAffineRows batch first d × (Fin b₀ ⊕ D),
      let p := fixedFirstLiteralFrame n e (lam t.1.1) (ed t.1.2)
      let r := p.comp (LinearMap.inl K _ _)
      let θ := p.comp (LinearMap.inr K _ _)
      x (firstAffineFrameVar batch first t) =
        t.2.elim (fun j => E r (Pi.single j 1)) (fun j => (θ + C r) (Pi.single j 1))) :
    Submodule.span K (Set.range (fun l : Fin d =>
      (fixedPCovectorOfRow (fun y => affineNormalDecodedH x i.val (.inl y) l)).coprod
        (fixedPCovectorOfRow (fun y => affineNormalDecodedH x i.val (.inr y) l)))) =
    (LinearMap.range (firstBatchChangedRow E C (shiftBlockFixedFirstRows n e ξ η false) -
      lam i • LinearMap.inl K _ _)).dualAnnihilator := by
  classical
  let F := shiftBlockFixedFirstRows n e ξ η false
  let p := fun l : Fin d => fixedFirstLiteralFrame n e (lam i) (ed l)
  let r := fun l => (p l).comp (LinearMap.inl K _ _)
  let θ := fun l => (p l).comp (LinearMap.inr K _ _)
  have hP (l) : (r l).coprod (θ l) = p l := by
    apply LinearMap.ext
    rintro ⟨v,w⟩
    change p l (v,0) + p l (0,w) = p l (v,w)
    rw [← map_add]
    simp
  have hOld : Submodule.span K (Set.range (fun l => (r l).coprod (θ l))) =
    (LinearMap.range (F - lam i • LinearMap.inl K _ _)).dualAnnihilator := by
    simp only [hP]
    change Submodule.span K (Set.range (fixedFirstLiteralFrame n e (lam i) ∘ ed)) = _
    rw [Set.range_comp,ed.surjective.range_eq,Set.image_univ]
    ext φ
    rw [shiftBlock_fixed_first_pencil_entire n e ξ η, Submodule.mem_dualAnnihilator]
    constructor
    · rintro h z ⟨v,rfl⟩
      exact h v
    · intro h v
      exact h _ ⟨v,rfl⟩
  rw [← firstBatch_changed_entire_pencil_frame E C F (lam i) r θ hOld]
  congr 2
  funext l
  congr 1
  · apply LinearMap.pi_ext
    intro j a
    rw [show (Pi.single j a : Fin b₀ → K) = a • Pi.single j 1 by
      funext j'
      by_cases hj : j' = j <;> simp [hj,smul_eq_mul]]
    rw [map_smul,map_smul,fixedPCovectorOfRow_apply,dotProduct_single]
    have hh := hx ((i,l),.inl j)
    change x (.inr (.inl (i.val,.inl j,l))) = E (r l) (Pi.single j 1) at hh
    simpa only [affineNormalDecodedH,mul_one] using congrArg (fun z : K => a • z) hh
  · apply LinearMap.pi_ext
    intro j a
    rw [show (Pi.single j a : D → K) = a • Pi.single j 1 by
      funext j'
      by_cases hj : j' = j <;> simp [hj,smul_eq_mul]]
    rw [map_smul,map_smul,fixedPCovectorOfRow_apply,dotProduct_single]
    have hh := hx ((i,l),.inr j)
    change x (.inr (.inl (i.val,.inr j,l))) = (θ l+C (r l)) (Pi.single j 1) at hh
    simpa only [affineNormalDecodedH,mul_one] using congrArg (fun z : K => a • z) hh

#print axioms actual_first_Q_columns_entire
end RectangularH3.SharedSpine
