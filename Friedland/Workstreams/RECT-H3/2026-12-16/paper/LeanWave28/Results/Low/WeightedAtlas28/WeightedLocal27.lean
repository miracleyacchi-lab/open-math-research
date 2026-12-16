import WeightedEnd
import RectMarkOpen

/-!
Mixed weighted batches need only a chart that realizes the relevant rows,
not a common coordinate enumeration. Transport the full system, including
the masked dependent rows and divided differences. The local equivalent
enumerations are discarded before intersecting opens in the *same*
global parameter space.
-/
namespace RectangularH3.OneSided.Many.Weighted
noncomputable section
set_option linter.unusedSectionVars false
variable {m : ℕ} {P Q D E U : Type*} [Fintype P] [Fintype Q] [Fintype U]

theorem mask_pull (e : P ≃ Q) (ρ : Equiv.Perm (Fin m))
    (g : P → Fin m) (g' : Q → Fin m) (hg : ∀ p, g' (e p)=ρ (g p))
    (v : SharedVar Q → ℂ) (d : Fin m) :
    mask g d (v ∘ sharedRename e)=mask g' (ρ d) v ∘ sharedRename e := by
  funext r
  rcases r with ⟨p,q⟩|j
  · change (if g p=d then v (.inl (e p,e q)) else 0) =
        (if g' (e p)=ρ d then v (.inl (e p,e q)) else 0)
    simp only [hg,ρ.injective.eq_iff]
  · rfl

theorem mix_pull (e : P ≃ Q) (wt : Weight P U m) (wt' : Weight Q U m)
    (a : Labels P m) (b : Labels Q m) (hw : ∀ u, wt a u=wt' b u) (f : U × Q → ℂ) :
    mix wt a (fun z => f (z.1,e z.2))=mix wt' b f ∘ e := by
  funext p
  simp only [mix,hw,Function.comp_apply]

/-- Relabelling only has to preserve rows used in the source proof. -/
theorem relabel_kills (e : P ≃ Q) (ρ : Equiv.Perm (Fin m))
    (g : P → Fin m) (g' : Q → Fin m) (hg : ∀ p, g' (e p)=ρ (g p))
    (tag : Tags P D m) (wt : Weight P U m) (k : D)
    (tag' : Tags Q E m) (wt' : Weight Q U m) (k' : E)
    (ht : ∀ d i, tag (pick d i)=k →
      tag' (pick (ρ d) (e.optionCongr i))=k' ∧
       ∀ u, wt (pick d i) u = wt' (pick (ρ d) (e.optionCongr i)) u)
    (s : Option Q → ℂ) (lam : Q → ℂ) (v : SharedVar Q → ℂ)
    (h : Kills g tag wt k (s ∘ e.optionCongr) (lam ∘ e) (v ∘ sharedRename e)) :
    Kills g' tag' wt' k' s lam v := by
  intro f h₀ h₁ h₂
  have hz : (fun z : U × P => f (z.1,e z.2))=0 := by
    apply h
    · intro d i hi
      obtain ⟨ht',hw⟩ := ht d i hi
      rw [mask_pull e ρ g g' hg, mix_pull e wt wt' _ _ hw,first_reindex]
      exact h₀ _ _ ht'
    · intro d i hi
      obtain ⟨ht',hw⟩ := ht d i hi
      rw [mask_pull e ρ g g' hg, mix_pull e wt wt' _ _ hw,second_reindex]
      exact h₁ _ _ ht'
    · intro d i hi
      obtain ⟨ht',hw⟩ := ht d i hi
      rw [mask_pull e ρ g g' hg, mix_pull e wt wt' _ _ hw,third_reindex]
      exact h₂ _ _ ht'
  funext ⟨u,q⟩
  obtain ⟨p,rfl⟩ := e.surjective q
  exact congrFun hz (u,p)

theorem relabel_generic [DecidableEq D] (e : P ≃ Q) (ρ : Equiv.Perm (Fin m))
    (g : P → Fin m) (g' : Q → Fin m) (hg : ∀ p, g' (e p)=ρ (g p))
    (tag : Tags P D m) (wt : Weight P U m) (k : D)
    (tag' : Tags Q E m) (wt' : Weight Q U m) (k' : E)
    (ht : ∀ d i, tag (pick d i)=k →
      tag' (pick (ρ d) (e.optionCongr i))=k' ∧
       ∀ u, wt (pick d i) u = wt' (pick (ρ d) (e.optionCongr i)) u)
    (s : Option Q → ℂ) (lam : Q → ℂ)
    (h : ∃ v, Kills g tag wt k (s ∘ e.optionCongr) (lam ∘ e) v) :
    Contact.Generic (Kills g' tag' wt' k' s lam) := by
  apply (generic_reindex (sharedRename e) _ (open_kills _ _ _ _ _ _ h)).mono
  exact relabel_kills e ρ g g' hg tag wt k tag' wt' k' ht s lam

#print axioms mask_pull
#print axioms relabel_kills
#print axioms relabel_generic
end
end RectangularH3.OneSided.Many.Weighted
