import CoreFanHigherLiteralAmbient416
import CoreFanHigherRealizedReadback432

namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial
noncomputable section

abbrev HigherPinnedAmbient571 (p s k d r E : ℕ) :=
  HigherAmbientVar412 (HigherLiteralMarks416 (Fin r) (HigherFirst432 p s) (HigherSecond432 k d)) (Fin r) (Fin E)

def higherPinnedValue571 {p s k d r E : ℕ}
    (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r) :
    HigherPinnedAmbient571 p s k d r E → Option ℂ := by
  classical
  exact fun
    | .inl (.inl (i,j)) => if h : i ∈ Set.range sel then
        some (if j=.inl (mark ((Equiv.ofInjective sel sel.injective).symm ⟨i,h⟩)) then 1 else 0) else none
    | .inl (.inr (i,j)) => if h : i ∈ Set.range sel then
        some (if j=.inl ((Equiv.ofInjective sel sel.injective).symm ⟨i,h⟩) then 1 else 0) else none
    | .inr _ => none

def higherPin571 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (u : HigherPinnedAmbient571 p s k d r E → ℂ) : HigherPinnedAmbient571 p s k d r E → ℂ :=
  fun i => (higherPinnedValue571 mark sel i).getD (u i)

def HigherPinned571 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) : Prop :=
  (∀ l i, z (.inl (.inl (sel l,i)))=(if i=.inl (mark l) then 1 else 0)) ∧
  (∀ l j, z (.inl (.inr (sel l,j)))=(if j=.inl l then 1 else 0))

theorem higher_pin_selected571 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) : HigherPinned571 mark sel (higherPin571 mark sel z) := by
  classical
  have hs (l : Fin k) :
      (Equiv.ofInjective sel sel.injective).symm ⟨sel l,⟨l,rfl⟩⟩=l :=
    (Equiv.ofInjective sel sel.injective).symm_apply_apply l
  refine ⟨fun l i => ?_,fun l i => ?_⟩ <;>
    simp [higherPin571,higherPinnedValue571,show sel l ∈ Set.range sel from ⟨l,rfl⟩,hs l]

theorem higher_pin_eq_self571 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ) (hz : HigherPinned571 mark sel z) :
    higherPin571 mark sel z=z := by
  classical
  funext v
  rcases v with ((⟨i,j⟩|⟨i,j⟩)|i)
  · by_cases hi : i∈Set.range sel
    · obtain ⟨l,rfl⟩ := hi
      exact (higher_pin_selected571 mark sel z).1 l j |>.trans (hz.1 l j).symm
    · simp [higherPin571,higherPinnedValue571,hi]
  · by_cases hi : i∈Set.range sel
    · obtain ⟨l,rfl⟩ := hi
      exact (higher_pin_selected571 mark sel z).2 l j |>.trans (hz.2 l j).symm
    · simp [higherPin571,higherPinnedValue571,hi]
  · rfl

def higherPinPoly571 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r) :
    MvPolynomial (HigherPinnedAmbient571 p s k d r E) ℂ →ₐ[ℂ]
      MvPolynomial (HigherPinnedAmbient571 p s k d r E) ℂ :=
  bind₁ fun i => ((higherPinnedValue571 mark sel i).map C).getD (X i)

theorem higher_pin_poly_eval571 {p s k d r E : ℕ} (mark : Fin k ↪ Fin p) (sel : Fin k ↪ Fin r)
    (z : HigherPinnedAmbient571 p s k d r E → ℂ)
    (f : MvPolynomial (HigherPinnedAmbient571 p s k d r E) ℂ) :
    eval z (higherPinPoly571 mark sel f)=eval (higherPin571 mark sel z) f := by
  change aeval z (bind₁ (fun i => ((higherPinnedValue571 mark sel i).map C).getD (X i)) f)=_
  rw [aeval_bind₁]
  change (aeval (fun i => aeval z (((higherPinnedValue571 mark sel i).map C).getD (X i)))) f =
    aeval (higherPin571 mark sel z) f
  congr 2
  funext i
  unfold higherPin571
  cases h : higherPinnedValue571 mark sel i <;> simp

#print axioms higher_pin_poly_eval571
#print axioms higher_pin_selected571
end
end RectangularH3.FortyEight.SmallWide
