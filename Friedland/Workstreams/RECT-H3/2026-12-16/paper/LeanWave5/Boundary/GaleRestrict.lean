import GaleCells
import Mathlib.Logic.Equiv.Fintype

/-! A partially filled block is a column restriction of a genuinely
witnessed full block. Unused positions are set to zero in the argument,
not sampled as additional tensor labels. -/
namespace RectangularH3.Gale
open Nodal
noncomputable section

variable {S U R J A B : Type*} [Fintype S] [Fintype U] [Fintype R]
variable [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem extend_emb (i : U ↪ S) (s : U ↪ R)
    (hc : Fintype.card S ≤ Fintype.card R) :
    ∃ e : S ↪ R, ∀ u, e (i u) = s u := by
  obtain ⟨e⟩ : Nonempty (S ↪ R) := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ i) s
    (e.injective.comp i.injective) s.injective
  exact ⟨e.trans σ.toEmbedding,hσ⟩

omit [Fintype R] in
theorem restrict_direct {i : U ↪ S} {e : S ↪ R} {M : J → S → ℂ}
    {x : R → A → ℂ} {y : R → B → ℂ} (h : GaleDirect e M x y) :
    GaleDirect (i.trans e) (fun j u => M j (i u)) x y := by
  classical
  intro F hF hsum t
  let G : S → B → A → ℂ := Function.extend i F 0
  have hG (u : U) : G (i u) = F u := i.injective.extend_apply _ _ _
  have hzero (v : S) (hv : v ∉ Set.range i) : G v = 0 := by
    unfold G
    rw [Function.extend_apply' _ _ _ hv]
    rfl
  have hAnn (v : S) : Ann x y (e v) (G v) := by
    by_cases hv : v ∈ Set.range i
    · obtain ⟨u,rfl⟩ := hv
      simpa only [hG,Function.Embedding.trans_apply] using hF u
    · rw [hzero v hv]
      exact ann_zero _ _ _
  have hs (j : J) (k : B) (a : A) : ∑ v, M j v*G v k a = 0 := by
    refine Eq.trans ?_ (hsum j k a)
    symm
    apply Fintype.sum_of_injective i i.injective
    · intro v hv
      rw [hzero v hv]
      simp
    · intro u
      rw [hG]
  exact (hG t).symm.trans (h G hAnn hs (i t))

theorem restrict_witness (i : U ↪ S) (s : U ↪ R)
    (hc : Fintype.card S ≤ Fintype.card R) (M : J → S → ℂ)
    (h : ∀ e : S ↪ R, ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, GaleDirect e M x y) :
    ∃ x : R → A → ℂ, ∃ y : R → B → ℂ, GaleDirect s (fun j u => M j (i u)) x y := by
  obtain ⟨e,he⟩ := extend_emb i s hc
  obtain ⟨x,y,hxy⟩ := h e
  have hcomp : (i.trans e : U → R) = s := funext he
  exact ⟨x,y,hcomp ▸ restrict_direct hxy⟩

#print axioms restrict_witness
end
end RectangularH3.Gale
