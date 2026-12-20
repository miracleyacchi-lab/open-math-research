import SixOneActualLimitPhysical
import Mathlib.Logic.Equiv.Set
namespace RectangularH3.FirstAxes.SixOne
open SixOneLiteralOwner Matrix
open scoped BigOperators
noncomputable section
variable {A B D : Type*} {L : A → Type*}

def literalResidualLabels {O E : A → Type*}
    (la : (g : A) → O g ↪ Sigma L) (ld : (g : A) → E g ↪ D)
    (τ : D → A) (hτ : ∀ g j, τ (ld g j) = g) :
    (Sigma (fun g => O g ⊕ E g)) ↪ (((Sigma L × A) ⊕ (Sigma L × B)) ⊕ D) where
  toFun := fun p => p.2.elim
    (fun j => Sum.inl (Sum.inl (la p.1 j,p.1))) (fun j => Sum.inr (ld p.1 j))
  inj' := by
    rintro ⟨g,j⟩ ⟨h,k⟩ he
    rcases j with j|j <;> rcases k with k|k
    · have h' := Sum.inl.inj (Sum.inl.inj he)
      have hg : g=h := congrArg Prod.snd h'
      subst h
      have hj : j=k := (la g).injective (congrArg Prod.fst h')
      subst k
      rfl
    · cases he
    · cases he
    · have h' := Sum.inr.inj he
      have hg : g=h := (hτ g j).symm.trans ((congrArg τ h').trans (hτ h k))
      subst h
      have hj := (ld g).injective h'
      subst k
      rfl
end
end RectangularH3.FirstAxes.SixOne
