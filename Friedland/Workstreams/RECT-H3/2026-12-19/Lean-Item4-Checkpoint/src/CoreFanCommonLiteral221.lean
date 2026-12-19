import SmallWideCoreCharts149
import SmallWideCoreOrderedMatrix151

/-! Simultaneous ordered *physical* rank tests. A same-type distinct
occurrence is evaluated on two lists. The diagonal is not a variable
identification in a cross matrix: it has the first-factor derivatives. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {n q R : S → ℕ} {p k : ℕ}
variable {σ : S → Type*}

def coreOccurrence221
    (X : ∀ g, (σ g → ℂ) → Fin (R g) → Fin p → ℂ)
    (Y : ∀ g, (σ g → ℂ) → Fin (R g) → Fin (n g) → ℂ)
    (Z : ∀ g, (σ g → ℂ) → Fin p → Fin (n g) → Fin (q g) → ℂ)
    (w : ((g : S) × σ g) → ℂ) : Blocks149 n q R p where
  x l := X l.1 (fun i => w ⟨l.1,i⟩) l.2
  y g := Y g (fun i => w ⟨g,i⟩)
  F g := Z g (fun i => w ⟨g,i⟩)

theorem core_common_literal221
    (X : ∀ g, (σ g → ℂ) → Fin (R g) → Fin p → ℂ)
    (Y : ∀ g, (σ g → ℂ) → Fin (R g) → Fin (n g) → ℂ)
    (Z : ∀ g, (σ g → ℂ) → Fin p → Fin (n g) → Fin (q g) → ℂ)
    (Valid : ∀ g, (σ g → ℂ) → Prop)
    (hValid : ∀ g, Contact.Generic (Valid g))
    (hDiag : ∀ g, Contact.Generic (fun w : σ g → ℂ =>
      Function.Injective (coreOrderedMatrix151 (k := k) (X g w) (Y g w) (Z g w)
        (fun l i d => ∑ j, Y g w l j * Z g w i j d)).mulVec))
    (hCross : ∀ g h, g ≠ h →
      Contact.Generic (fun w : σ g ⊕ σ h → ℂ =>
        Function.Injective (coreOrderedMatrix151 (k := k)
          (X g (w ∘ Sum.inl)) (Y g (w ∘ Sum.inl)) (Z h (w ∘ Sum.inr)) 0).mulVec)) :
    Contact.Generic (fun w : ((g : S) × σ g) → ℂ =>
      (∀ g, Valid g (fun i => w ⟨g,i⟩)) ∧
      ∀ β, LiteralCotangent149 (coreOccurrence221 X Y Z w) k β → β = 0) := by
  let Diag (g : S) (w : σ g → ℂ) := Valid g w ∧
    Function.Injective (coreOrderedMatrix151 (k := k) (X g w) (Y g w) (Z g w)
      (fun l i d => ∑ j, Y g w l j * Z g w i j d)).mulVec
  have hd (g : S) : Contact.Generic (Diag g) := (hValid g).and (hDiag g)
  apply (core_common_charts149 σ Diag _ hd hCross).mono
  intro w hw
  refine ⟨fun g => (hw.1 g).1,?_⟩
  intro β hβ
  apply whole_cotangent_zero_of_ordered149 _ _ β hβ
  intro g h B hB
  have hEq := ordered_mem_raw_kernel151 _ g h B hB
  have hi : Function.Injective
      (actualCoreOrderedMatrix151 (k := k) (coreOccurrence221 X Y Z w) g h).mulVec := by
    by_cases hh : g=h
    · subst h
      simpa only [actualCoreOrderedMatrix151,coreOccurrence221,dif_pos rfl] using (hw.1 g).2
    · simpa only [actualCoreOrderedMatrix151,coreOccurrence221,dif_neg hh,Pi.zero_def,
        Function.comp_def,Sum.elim_inl,Sum.elim_inr] using hw.2 g h hh
  have he := hi (hEq.trans (Matrix.mulVec_zero _).symm)
  funext l d
  exact congrFun he (l,d)

#print axioms core_common_literal221
end RectangularH3.FortyEight.SmallWide
