import CoreFanFiberDensity198
import SmallWideCoreActualDominance156

/-! Choose the base and reserve scalar values on one actual graph point,
rather than choosing two points independently. The remaining input is
density in the scalar fibre on every allowed base point. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
variable {G : Type*} [Fintype G] [DecidableEq G]
variable {n q R : G → ℕ} {p k : ℕ}

theorem coreFan_joint_chart199 (D : Blocks149 n q R p)
    (hRows : ∀ i : Fin p, i.val < k →
      Function.Injective (markedMatrix156 (flatCore156 (seedCore156 D)) i).mulVec)
    (hRad : LinearIndependent ℂ (literalRadial149 D))
    (hKer : LinearMap.ker (coreQuotient152 D) =
      Submodule.span ℂ (Set.range (literalRadial149 D)))
    (hSurj : Function.Surjective (coreQuotient152 D))
    (hOrd : ∀ g h (B : Fin (R g) → Fin (q h) → ℂ), OrderedCotangent149 D k g h B → B = 0) :
    ∃ L : Fin p → Matrix (Col149 n) (Out149 q) ℂ,
      (∀ i : Fin p, i.val < k →
        L i * markedMatrix156 (flatCore156 (seedCore156 D)) i = 1) ∧
      ∀ (X Y : Type) [Fintype Y]
        (E : LinearMap.range (graphProject154 (n := n) (markedProject156 D L k)) ≃ₗ[ℂ] (Y → ℂ))
        (realize : (X → ℂ) → LinearMap.range
          (graphProject154 (n := n) (markedProject156 D L k)) → Prop)
        (_fiberOpen : ∀ z ∈ coreGraphImage156 D L k, ∀ P : MvPolynomial X ℂ, P ≠ 0 →
          ∃ x, realize x z ∧ eval x P ≠ 0)
        (P : MvPolynomial (X ⊕ Y) ℂ), P ≠ 0 →
        ∃ x z, z ∈ coreGraphImage156 D L k ∧ realize x z ∧
          eval (Sum.elim x (E z)) P ≠ 0 := by
  obtain ⟨L,hL,hDense⟩ := core_actual_dominance156 (k:=k) D hRows hRad hKer hSurj hOrd
  refine ⟨L,hL,?_⟩
  intro X Y _ E realize fiberOpen P hp
  let base (y : Y → ℂ) := E.symm y ∈ coreGraphImage156 D L k
  have hb (f : MvPolynomial Y ℂ) (hf : f ≠ 0) : ∃ y, base y ∧ eval y f ≠ 0 := by
    obtain ⟨z,hz,hfz⟩ := hDense Y E f hf
    exact ⟨E z,by simpa [base] using hz,hfz⟩
  obtain ⟨x,y,hy,hxy,hP⟩ := coreFan_fiber_density198 base
    (fun x y => realize x (E.symm y)) hb (fun y hy => fiberOpen (E.symm y) hy) P hp
  exact ⟨x,E.symm y,hy,hxy,by simpa using hP⟩

#print axioms coreFan_joint_chart199
end RectangularH3.FortyEight.SmallWide
