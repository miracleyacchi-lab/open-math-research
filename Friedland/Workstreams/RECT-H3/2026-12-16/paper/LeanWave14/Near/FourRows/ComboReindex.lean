import ComboMark
import RectMarkOpen

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {P Q D : Type*} [Fintype P] [Fintype Q] [Fintype D]

theorem combo_reindex (e : P ≃ Q) (m : Option P → D → ℂ)
    (s : Option P → ℂ) (lam : P → ℂ)
    (h : Contact.Generic (ComboKills m s lam)) :
    Contact.Generic (ComboKills (m ∘ e.symm.optionCongr) (s ∘ e.symm.optionCongr) (lam ∘ e.symm)) := by
  apply (generic_reindex (sharedRename e) _ h).mono
  intro w hw f h0 h1 h2
  let g : D × P → ℂ := fun (d,p) => f (d,e p)
  have ha (j : Option P) : markAt m j g =
      markAt (m ∘ e.symm.optionCongr) (e.optionCongr j) f ∘ e := by
    funext p
    have je : e.symm.optionCongr (e.optionCongr j) = j := by
      rw [Equiv.optionCongr_symm]
      exact e.optionCongr.symm_apply_apply j
    simp only [markAt,g,Function.comp_apply,je]
  have hz := hw g
    (fun j => by
      rw [ha,first_reindex]
      exact h0 _)
    (fun j => by
      rw [ha]
      have H := second_reindex e w (lam ∘ e.symm)
        (markAt (m ∘ e.symm.optionCongr) (e.optionCongr j) f) j
      have he : (lam ∘ e.symm) ∘ e = lam := by ext p; simp
      rw [he] at H
      exact H.trans (h1 _))
    (fun j => by
      rw [ha]
      have H := third_reindex e w (s ∘ e.symm.optionCongr) j
        (markAt (m ∘ e.symm.optionCongr) (e.optionCongr j) f)
      have he : (s ∘ e.symm.optionCongr) ∘ e.optionCongr = s := by
        ext p
        exact congrArg s (by rw [Equiv.optionCongr_symm]; exact e.optionCongr.symm_apply_apply p)
      rw [he] at H
      exact H.trans (h2 _))
  funext ⟨d,p⟩
  obtain ⟨i,rfl⟩ := e.surjective p
  exact congrFun hz (d,i)

#print axioms combo_reindex
end
end RectangularH3.OneSided
