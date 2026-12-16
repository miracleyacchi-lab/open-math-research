import ContactOpen
import CommonHardG59
namespace RectangularH3.G59
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι] {b : ℕ}
def selectedY (s : Finset ι) : Matrix (Fin b) s (MvPolynomial (ι × Fin b) ℂ) :=
  fun j t => X (t.val,j)

omit [DecidableEq ι] in
theorem selected_span (s : Finset ι) (p : ι × Fin b → ℂ) :
    Submodule.span ℂ ((fun t j => p (t,j)) '' (s : Set ι)) = ⊤ ↔
      Function.Surjective ((selectedY s).map (eval p)).mulVec := by
  classical
  have hr : ((fun t j => p (t,j)) '' (s : Set ι)) =
      Set.range (fun (t : s) j => p (t.val,j)) := by
    ext x; constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.property,rfl⟩
  rw [hr]
  constructor
  · intro h w
    have hw : w ∈ Submodule.span ℂ (Set.range (fun (t : s) j => p (t.val,j))) := by
      rw [h]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨a,ha⟩ := hw
    refine ⟨a,?_⟩
    funext j
    simpa [Matrix.mulVec,dotProduct,selectedY,mul_comm] using congrFun ha j
  · intro h
    apply top_unique
    intro w _
    obtain ⟨a,ha⟩ := h w
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨a,?_⟩
    funext j
    simpa [Matrix.mulVec,dotProduct,selectedY,mul_comm] using congrFun ha j

/-- Every sufficiently long selected list spans on a principal open
in the single common old-mark parameter space. -/
theorem selected_generic_span (s : Finset ι) (h : b ≤ s.card) :
    Contact.Generic (fun p : ι × Fin b → ℂ =>
      Submodule.span ℂ ((fun t j => p (t,j)) '' (s : Set ι)) = ⊤) := by
  classical
  apply Contact.Generic.mono (Contact.generic_surjective (selectedY s) ?_)
  · intro p hp
    exact (selected_span s p).2 hp
  · let f : Fin b ↪ s :=
      (Fin.castLEEmb h).trans (Fintype.equivFinOfCardEq (by simp : Fintype.card s = s.card)).symm.toEmbedding
    let g : Fin b ↪ ι := f.trans ⟨Subtype.val,Subtype.val_injective⟩
    let p : ι × Fin b → ℂ := fun (t,j) => if t=g j then 1 else 0
    refine ⟨p,?_⟩
    intro T
    let q := Function.extend f T (fun _ => 0)
    refine ⟨q,?_⟩
    funext j
    have hh (t : s) : t.val = g j ↔ t = f j := Subtype.ext_iff.symm
    simp [Matrix.mulVec,dotProduct,selectedY,p,hh,q,Function.Injective.extend_apply f.injective]

theorem selected_generic_all {J : Type*} [Fintype J] (s : J → Finset ι)
    (h : ∀ j, b ≤ (s j).card) :
    Contact.Generic (fun p : ι × Fin b → ℂ => ∀ j,
      Submodule.span ℂ ((fun t k => p (t,k)) '' (s j : Set ι)) = ⊤) :=
  Contact.generic_forall (fun j => selected_generic_span (s j) (h j))

/-- All prescribed donor/recipient pairs with enough disjoint unreserved
labels acquire the exact common direction simultaneously. -/
theorem common_directions_generic {J : Type*} [Fintype J]
    (D R : J → Finset ι) (j₀ : J → ι) (hj : ∀ j, j₀ j ∈ D j)
    (h : ∀ j, b ≤ ((D j).erase (j₀ j) ∪ R j).card) :
    Contact.Generic (fun p : ι × Fin b → ℂ => ∀ j,
      let y := fun t k => p (t,k)
      ∃ w ∈ Submodule.span ℂ (y '' (D j : Set ι)),
        w ∈ Submodule.span ℂ (y '' (R j : Set ι)) ∧
        w-y (j₀ j) ∈ Submodule.span ℂ (y '' (((D j).erase (j₀ j) : Finset ι) : Set ι))) := by
  apply Contact.Generic.mono (selected_generic_all (fun j => (D j).erase (j₀ j) ∪ R j) h)
  intro p hp j
  apply common_reserved _ _ _ _ _ (hj j)
  simpa only [← Submodule.span_union, ← Set.image_union, ← Finset.coe_union] using hp j

#print axioms selected_generic_span
#print axioms common_directions_generic
end
end RectangularH3.G59
