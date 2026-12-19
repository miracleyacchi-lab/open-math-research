import CoreFanPhysicalIntrinsicSeed392
import CoreFanRecordAligned304

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Contact Filter
open scoped Topology
noncomputable section

/-- One rational rank seed can be transferred to the actual maximal-defect
open only when it is a seed of that same literal chart. At the transferred
point the derivative is identified on the actual chart germ and, after
physical output reindexing, has precisely the same vertical kernel. -/
theorem physical_actual_intrinsic_seed412
    {p s k B : ℕ} {O σ κ : Type} [Fintype O] [DecidableEq O]
    [Fintype σ] [Fintype κ]
    (mark : Fin k ↪ Fin p)
    (F : FanPrivate344 (Fin k) O (Fin B)) (P : Fin k → Matrix (Fin B) O ℂ)
    (E : range (fanPrivateProject344 F P) ≃ₗ[ℂ] (κ → ℂ))
    (den : MvPolynomial σ ℂ)
    (num : κ ⊕ (ReserveNonmark192 mark s × O) → MvPolynomial σ ℂ)
    (actual : (σ → ℂ) → Prop) (hActual : Generic actual)
    (literal : (σ → ℂ) → (κ ⊕ (ReserveNonmark192 mark s × O) → ℂ))
    (hLiteral : ∀ x, actual x → eval x den ≠ 0 →
      (fun y i => eval y (num i) / eval y den) =ᶠ[𝓝 x] literal)
    (seed : ∃ x, eval x den ≠ 0 ∧ Function.Surjective (fanRecordJac286 den num x).mulVec) :
    ∃ x, actual x ∧ eval x den ≠ 0 ∧
      ∃ dj : (σ → ℂ) →L[ℂ] (κ ⊕ (ReserveNonmark192 mark s × O) → ℂ),
      HasStrictFDerivAt literal dj x ∧
      let J := (physicalIntrinsicSplit392 mark F P E).toLinearMap.comp dj.toLinearMap
      Function.Surjective J ∧ ∀ v, J v = 0 ↔ dj v = 0 := by
  obtain ⟨x,hx,hd,_,hr⟩ :=
    fan_aligned_formal_record_of_seed304 den num 1 one_ne_zero actual hActual seed
  obtain ⟨dj,hdj,he,_⟩ := fan_rational_record_strictJac303 den num x hd
  have hs : Function.Surjective dj := by
    intro y
    obtain ⟨v,hv⟩ := hr y
    exact ⟨v,(he v).trans hv⟩
  refine ⟨x,hx,hd,dj,hdj.congr_of_eventuallyEq (hLiteral x hx hd),?_⟩
  refine ⟨(physicalIntrinsicSplit392 mark F P E).surjective.comp hs,?_⟩
  intro v
  let I := physicalIntrinsicSplit392 (s:=s) mark F P E
  change I (dj v) = 0 ↔ _
  rw [← map_zero I,I.injective.eq_iff]

#print axioms physical_actual_intrinsic_seed412
end
end RectangularH3.FortyEight.SmallWide
