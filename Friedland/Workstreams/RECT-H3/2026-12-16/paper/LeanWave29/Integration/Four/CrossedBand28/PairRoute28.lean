import PairPivot28
import WeightedLocal27

namespace RectangularH3.OneSided.Many.Pair
open _root_.RectangularH3.OneSided.Many.Symmetric
noncomputable section
set_option linter.unusedSectionVars false
variable {m d t : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

/-- A source pattern is ready for an opposite plane with d extra labels
if it kills outside a prescribed subset of at most d coordinates. -/
def Ready (m d : ℕ) (P : Type*) [Fintype P] : Prop :=
  ∃ (g : P → Fin m) (tag : Tags m P), Function.Surjective g ∧ Function.Surjective tag ∧
    ∃ t, t≤d ∧ ∃ tail : Fin t ↪ P,
      ∀ k, ∀ s : Option P → ℂ, Function.Injective s → ∀ l : P → ℂ, Function.Injective l →
        ∃ v, Local g tag k tail s l v

theorem lift_local (e : P ≃ Q) (g : P → Fin m) (tag : Tags m P) (k : Bucket m)
    (tail : Fin t ↪ P) (s : Option Q → ℂ) (l : Q → ℂ)
    (v : SharedVar Q → ℂ)
    (H : Local g tag k tail (s ∘ e.optionCongr) (l ∘ e) (v ∘ sharedRename e)) :
    Local (g ∘ e.symm) (tag ∘ (Equiv.sumCongr e (Equiv.refl (Fin m))).symm)
      k (e ∘ tail) s l v := by
  let E := Equiv.sumCongr e (Equiv.refl (Fin m))
  intro f h hf ht
  have h' : Tests g tag k (s ∘ e.optionCongr) (v ∘ sharedRename e) (f ∘ e) (h ∘ e) := by
    intro j i hi
    have hg (p : P) : (g ∘ e.symm) (e p)=(Equiv.refl (Fin m)) (g p) := by simp
    have htag : (tag ∘ E.symm) (pick j (e.optionCongr i))=k := by
      have hp : pick j (e.optionCongr i) = E (pick j i) := by cases i <;> rfl
      rw [hp,Function.comp_apply,Equiv.symm_apply_apply,hi]
    rw [Weighted.mask_pull e _ g (g ∘ e.symm) hg,first_reindex,first_reindex,third_reindex]
    exact ht j _ htag
  have hz := H (f ∘ e) (h ∘ e) (fun p => hf (e p)) h'
  intro q hq
  obtain ⟨p,rfl⟩ := e.surjective q
  exact hz p (by rintro ⟨i,rfl⟩; exact hq ⟨i,rfl⟩)

theorem move_ready (e : P ≃ Q) (H : Ready m d P) : Ready m d Q := by
  obtain ⟨g,tag,hg,ht,t,hb,tail,hv⟩ := H
  let E := Equiv.sumCongr e (Equiv.refl (Fin m))
  refine ⟨g ∘ e.symm,tag ∘ E.symm,hg.comp e.symm.surjective,ht.comp E.symm.surjective,
    t,hb,tail.trans e.toEmbedding,?_⟩
  intro k s hs l hl
  obtain ⟨v,h⟩ := hv k _ (hs.comp e.optionCongr.injective) _ (hl.comp e.injective)
  refine ⟨v ∘ (sharedRename e).symm,lift_local e g tag k tail s l _ ?_⟩
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using h

theorem realize [DecidableEq P] (ha : Ready m d P) (hb : Ready d m P)
    (s : Option P → ℂ) (hs : Function.Injective s) :
    ∃ (g : P → Fin m) (G : P → Fin d) (tag : Tags m P) (tag' : Tags d P),
      Function.Surjective tag ∧ Function.Surjective tag' ∧
      ∃ v w, Submodule.span ℂ (Set.range (sharedRel v))=⊤ ∧
        Submodule.span ℂ (Set.range (sharedRel w))=⊤ ∧
        (∀ i, Lock g G tag i s s v w) ∧ (∀ i, Lock G g tag' i s s w v) := by
  obtain ⟨g,tag,hg,ht,t,hb0,tail,hv⟩ := ha
  obtain ⟨G,tag',hG,hT,t',hb',tail',hw⟩ := hb
  refine ⟨g,G,tag,tag',ht,hT,simultaneous g G tag s s tag' ?_ ?_⟩
  · intro k
    exact lock_of_local g G tag k tail (Fin.castLEEmb hb0) hG s s hs (hv k s hs)
  · intro k
    exact lock_of_local G g tag' k tail' (Fin.castLEEmb hb') hg s s hs (hw k s hs)

#print axioms move_ready
#print axioms realize
end
end RectangularH3.OneSided.Many.Pair
