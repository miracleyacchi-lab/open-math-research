import HigherActualOwnerIteration1312Relink1328
import HigherT0SlotReadback0925Relink1328

namespace RectangularH3.LowDeficit
open LinearMap Matrix

/-- The three actual leading owners remain sufficient for the slot load
after all later two-edge appends. This supplies both onto inputs of the
physical scalar-join consumer from the same initial core. -/
theorem higher_actual_preserved_lead1732
    {B E : ℕ}
    (F : Bool ⊕ Unit → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (l r root : Bool ⊕ Unit) (A C : ℕ → Module.End ℂ (Fin B → ℂ)) (n : ℕ)
    (hF : Function.Surjective (higherRowSum F))
    (e : Fin 3 ≃ Bool ⊕ Unit) :
    let G := higherOwnerTable F root l r A C n
    let own := higherOwnerKeep n ∘ e
    Function.Surjective (higherRowSum G) ∧
      Function.Surjective (higherT0PhysicalSlotLead G own).mulVec := by
  classical
  dsimp only
  let G := higherOwnerTable F root l r A C n
  let own := higherOwnerKeep n ∘ e
  have hg (i : Bool ⊕ Unit) : G (higherOwnerKeep n i) = F i :=
    higher_owner_table_keeps1312 F root l r A C n i
  have hRow (v : Fin E → ℂ) : ∃ w : Fin 3 × Fin B → ℂ,
      (higherT0PhysicalSlotLead G own).mulVec w = v := by
    obtain ⟨u,hu⟩ := hF v
    let w : Fin 3 × Fin B → ℂ := fun t => u (e t.1) t.2
    refine ⟨w,?_⟩
    have he : (higherT0PhysicalSlotLead G own).mulVec w =
        ∑ i, G (own i) (u (e i)) := by
      funext k
      change (∑ t, higherT0PhysicalSlotLead G own k t * w t) =
        (∑ i, G (own i) (u (e i))) k
      rw [Fintype.sum_prod_type, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact congrFun (higher_t0_slot_lead_exact G own i (u (e i))) k
    rw [he,← hu]
    simp only [own,Function.comp_apply,hg,higherRowSum,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.proj_apply]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  refine ⟨?_,hRow⟩
  intro v
  obtain ⟨w,hw⟩ := hRow v
  let f (j : Fin 3) : higherOwnerRows (Bool ⊕ Unit) n → (Fin B → ℂ) :=
    Pi.single (own j) (fun b => w (j,b))
  refine ⟨∑ j, f j,?_⟩
  have hEval (j : Fin 3) : higherRowSum G (f j) =
      (higherT0PhysicalSlotLead G own).submatrix _root_.id (fun k => (j,k)) *ᵥ (fun b => w (j,b)) := by
    rw [higher_t0_slot_lead_exact]
    simp only [f,higherRowSum,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_apply]
    rw [Finset.sum_eq_single (own j)]
    · simp
    · intro d _ hd
      simp [hd]
    · simp
  rw [map_sum]
  rw [show (∑ j, higherRowSum G (f j)) = ∑ j, (higherT0PhysicalSlotLead G own).submatrix _root_.id (fun k => (j,k)) *ᵥ (fun b => w (j,b)) from Finset.sum_congr rfl (fun j _ => hEval j)]
  rw [← hw]
  funext a
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply]

#print axioms higher_actual_preserved_lead1732
end RectangularH3.LowDeficit
