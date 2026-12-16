import CommonProjection28
import LiftEquations28
import MovingJets28

/-! Concrete outside variable permutation. Relabelled lifts may change by
    arbitrary selected radial terms and arbitrary changes of spanning list.
    No individual lifted section or frame needs to be equivariant. -/
namespace RectangularH3.FortyEight
open Module Matrix MvPolynomial
noncomputable section
variable {a b r N p ρ : ℕ}

def permuteMarks28 (a b : ℕ) (τ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Marks25 r a b) :=
  Equiv.prodCongr τ (Equiv.refl _)

def StableLifts28 (out : Fin N ↪ Fin r)
    (X : Fin p → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ) : Prop :=
  ∀ τ : Equiv.Perm (Fin r), (∀ i ∉ Set.range out, τ i = i) →
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      ∀ l, sectionValue28 (z ∘ permuteMarks28 a b τ) (X l) ∈
        selectedRadials28 out z ⊔ Submodule.span ℂ (Set.range (fun l => sectionValue28 z (X l))))

theorem selected_equivariant28 (out : Fin N ↪ Fin r)
    (τ : Equiv.Perm (Fin r)) (hτ : ∀ i ∉ Set.range out, τ i = i)
    (z : Marks25 r a b → ℂ) :
    selectedRadials28 out (z ∘ permuteMarks28 a b τ) = selectedRadials28 out z := by
  unfold selectedRadials28
  apply congrArg (Submodule.span ℂ)
  apply Set.image_congr
  intro i hi
  change i ∉ Set.range out at hi
  change Radial25 z (τ i) = Radial25 z i
  rw [hτ i hi]

theorem lift_symmetry28 (out : Fin N ↪ Fin r)
    (X : Fin p → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hs : StableLifts28 out X) :
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      let U := fullRelations28 (selectedRadials28 out z) (fun l => sectionValue28 z (X l))
        (fun i => Radial25 z (out i))
      ∀ s t : Fin ρ ↪ Fin N, finrank ℂ (U.map (restrict28 s)) =
        finrank ℂ (U.map (restrict28 t))) := by
  classical
  let D := (Set.range out)ᶜ
  let R := fun i => radialSection28 a b (out i)
  let Q := fun d : D => radialSection28 a b d.val
  let A := augmented28 R X Q
  let e : Fin N ↪ (Fin N ⊕ Fin p ⊕ D) := ⟨Sum.inl,Sum.inl_injective⟩
  apply common_projection28 A e
  · refine ⟨1,one_ne_zero,?_⟩
    intro z _
    have he : Set.range (fun d : D => sectionValue28 z (Q d)) =
        Radial25 z '' (Set.range out)ᶜ := by
      change Set.range (fun d : D => sectionValue28 z (radialSection28 a b d.val)) = _
      simp_rw [radial_value28]
      change Set.range (Radial25 z ∘ ((↑) : D → Fin r)) = _
      rw [Set.range_comp,Subtype.range_coe]
    rw [show A = augmented28 R X Q from rfl]
    unfold e
    rw [augmented_relations28,he]
    unfold R
    simp_rw [radial_value28]
    rfl
  · intro π
    let τ := Equiv.Perm.viaFintypeEmbedding π.symm out
    have hτ : ∀ i ∉ Set.range out, τ i = i :=
      fun _ hi => Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi
    refine ⟨permuteMarks28 a b τ,(hs τ hτ).mono ?_⟩
    intro z hx v hv
    let y := z ∘ permuteMarks28 a b τ
    let W := selectedRadials28 out z ⊔ Submodule.span ℂ (Set.range (fun l => sectionValue28 z (X l)))
    let V := selectedRadials28 out y ⊔ Submodule.span ℂ (Set.range (fun l => sectionValue28 y (X l)))
    have hle : V ≤ W := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rw [show selectedRadials28 out y = _ from selected_equivariant28 out τ hτ z]
        exact le_sup_left
      · rintro _ ⟨l,rfl⟩
        exact hx l
    have he : (∑ i, v (π i) • Radial25 z (out i)) = ∑ i, v i • Radial25 y (out i) := by
      rw [← Equiv.sum_comp π (fun i => v i • Radial25 y (out i))]
      apply Finset.sum_congr rfl
      intro i _
      change v (π i) • Radial25 z (out i) = v (π i) • Radial25 z (τ (out (π i)))
      simp [τ]
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero W).mpr
    change (∑ i, v (π i) • Radial25 z (out i)) ∈ W
    rw [he]
    exact hle ((Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hv))

#print axioms selected_equivariant28
#print axioms lift_symmetry28
end
end RectangularH3.FortyEight
