import ContactColumns
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Sigma

/-! CORE_FANS and MARKED_FAN: simultaneous specializing of all ordered
component rank charts on one configuration. Diagonal charts have one
copy of the block parameters, not two independently chosen copies. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial

theorem generic_injective_pull149 {X Y : Type*} (f : X ↪ Y) (P : (X → ℂ) → Prop)
    (h : Contact.Generic P) : Contact.Generic (fun z : Y → ℂ => P (z ∘ f)) := by
  rcases h with ⟨u,hu,hop⟩
  refine ⟨rename f u,?_ ,fun z hz => hop (z ∘ f) ?_⟩
  · intro he
    exact hu ((rename_injective f f.injective) (by simpa only [map_zero] using he))
  · simpa only [eval_rename] using hz

variable {G : Type*} [Fintype G] (σ : G → Type*)

private def coreOneEmbedding149 (g : G) : σ g ↪ (g : G) × σ g :=
  ⟨Sigma.mk g, by intro i j h; injection h⟩

private def coreTwoEmbedding149 (g h : G) (hne : g ≠ h) :
    σ g ⊕ σ h ↪ (i : G) × σ i where
  toFun := Sum.elim (Sigma.mk g) (Sigma.mk h)
  inj' := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl ((coreOneEmbedding149 σ g).injective he)
    · exact False.elim (hne (congrArg Sigma.fst he))
    · exact False.elim (hne (congrArg Sigma.fst he).symm)
    · exact congrArg Sum.inr ((coreOneEmbedding149 σ h).injective he)

/-- A common rank chart for all physical block occurrences: one block
on the diagonal, and independent source and target variable positions on
different occurrences (even when their types happen to be equal). -/
theorem core_common_charts149
    (Diag : ∀ g, (σ g → ℂ) → Prop)
    (Cross : ∀ g h, ((σ g ⊕ σ h) → ℂ) → Prop)
    (hD : ∀ g, Contact.Generic (Diag g))
    (hC : ∀ g h, g ≠ h → Contact.Generic (Cross g h)) :
    Contact.Generic (fun z : ((i : G) × σ i) → ℂ =>
      (∀ g, Diag g (fun u => z ⟨g,u⟩)) ∧
      ∀ g h, g ≠ h → Cross g h (Sum.elim (fun u => z ⟨g,u⟩) (fun v => z ⟨h,v⟩))) := by
  classical
  have hd := Contact.generic_forall (fun g =>
    generic_injective_pull149 (coreOneEmbedding149 σ g) (Diag g) (hD g))
  have hc := Contact.generic_forall (fun g =>
    Contact.generic_forall (fun h : { h : G // g ≠ h } =>
      generic_injective_pull149 (coreTwoEmbedding149 σ g h.val h.property)
        (Cross g h.val) (hC g h.val h.property)))
  apply (hd.and hc).mono
  rintro z ⟨hdiag,hcross⟩
  refine ⟨hdiag,fun g h hne => ?_⟩
  have hh := hcross g ⟨h,hne⟩
  have he : z ∘ coreTwoEmbedding149 σ g h hne =
      Sum.elim (fun u => z ⟨g,u⟩) (fun v => z ⟨h,v⟩) := by
    funext i
    cases i <;> rfl
  rwa [← he]

#print axioms core_common_charts149
end RectangularH3.FortyEight.SmallWide
