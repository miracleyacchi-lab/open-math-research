import AxisFreeRelation
import GaleRestrict

/-! An unrestricted Gale packet assembler with heterogeneous row counts
and label capacities. No forced identity submatrix, matching or equality
of the total relation budget is required. -/
namespace RectangularH3.AxisGraph
open Gale
noncomputable section
variable {a b c R : ℕ} {T : Type} [Fintype T]

def Block (a b R n h : ℕ) : Prop :=
  ∀ s : Fin n ↪ Fin R, ∃ M : Fin h → Fin n → ℂ, ∃ x : Fin R → Fin a → ℂ,
    ∃ y : Fin R → Fin b → ℂ, GaleDirect s M x y

theorem assemble (n h : T → ℕ) (hr : ∀ t, n t ≤ R)
    (hc : c + (∑ t, h t) ≤ R) (hcaps : R ≤ ∑ t, n t)
    (hb : ∀ t, Block a b R (n t) (h t)) : ComplexSpan a b c R := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin R ↪ Σ t, Fin (n t)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using hcaps)
  let S (t : T) := {i : Fin R // (e i).1 = t}
  let s (t : T) : S t ↪ Fin R := ⟨Subtype.val,Subtype.val_injective⟩
  let j (t : T) : S t ↪ Fin (n t) :=
    ⟨fun i => Fin.cast (congrArg n i.property) (e i.val).2, by
      intro i k hh
      have he (i : S t) :
          e i.val = ⟨t,Fin.cast (congrArg n i.property) (e i.val).2⟩ := by
        have aux {u v : ℕ} (he : u=v) (l : Fin u) : HEq l (Fin.cast he l) := by subst v; rfl
        exact Sigma.ext i.property (aux (congrArg n i.property) (e i.val).2)
      exact Subtype.ext (e.injective ((he i).trans
        ((congrArg (fun y => Sigma.mk t y) hh).trans (he k).symm)))⟩
  have hex (t : T) : ∃ M : Fin (h t) → S t → ℂ, ∃ x : Fin R → Fin a → ℂ,
      ∃ y : Fin R → Fin b → ℂ, GaleDirect (s t) M x y := by
    obtain ⟨z,hz⟩ := extend_emb (j t) (s t) (by simpa using hr t)
    obtain ⟨M,x,y,hxy⟩ := hb t z
    have hj : ((j t).trans z : S t → Fin R) = s t := funext hz
    exact ⟨_,x,y,hj ▸ restrict_direct hxy⟩
  choose M hM using hex
  let L (u : Σ t, Fin (h t)) := Function.extend (s u.1) (M u.1 u.2) 0
  have hm (t : T) (k : Fin (h t)) (i : S t) : L ⟨t,k⟩ (s t i) = M t k i :=
    (s t).injective.extend_apply _ _ _
  have hz (t : T) (k : Fin (h t)) (i : Fin R) (hi : i ∉ Set.range (s t)) :
      L ⟨t,k⟩ i = 0 := by
    unfold L
    exact Function.extend_apply' _ _ _ hi
  have hcov (i : Fin R) : ∃ t, i ∈ Set.range (s t) :=
    ⟨(e i).1, ⟨i,rfl⟩, rfl⟩
  obtain ⟨x,y,hxy⟩ := common_gale_blocks s M L hM hm hz hcov
  exact span_of_relation L (by simpa [Fintype.card_sigma] using hc) x y hxy

#print axioms assemble
end
end RectangularH3.AxisGraph
