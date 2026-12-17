import NearLiteralSeats132
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Fill the unused cells with distinct ordinary exterior marks.
Allocating some packet derivatives to the other destination cannot
free packet evaluation labels counted here: the entire packet label
is reserved. -/
namespace RectangularH3.SmallWide.Near132
open Finset
noncomputable section

variable {P : Type*} [Fintype P] {len : P → ℕ} {r e : ℕ}

def Layout.load (L : Layout P len r e) (h : Fin e) : ℕ := by
  classical
  exact Fintype.card (L.At h)

def Layout.slotEquiv (L : Layout P len r e) (h : Fin e) :
    Fin (L.load h) ≃ L.At h := by
  classical
  exact (Fintype.equivFin _).symm

structure Complete (L : Layout P len r e) (E : Fin r → Prop) (K : ℕ) where
  mid : Fin e × Fin K → Fin r
  ev : Fin e × Fin K → Fin r
  midInj : ∀ h, Function.Injective (fun j => mid (h,j))
  midExt : ∀ q, E (mid q)
  evExt : ∀ q, E (ev q)
  consistent : ∀ q q', ev q = ev q' → q.1=q'.1
  from_ticket : ∀ q, mid q = ev q ∨
    ∃ t : L.Ticket, mid q = L.mid t ∧ ev q = L.ev t

/-- Count only the actual empty cells. Their number is at most the
number of exterior labels not belonging to either reserved packet
list, by the exact strict-H3 receiver inequality. -/
theorem fill_available (L : Layout P len r e) (E : Fin r → Prop) [DecidablePred E]
    (hE : ∀ u, E (L.label u)) (K : ℕ) (caps : ∀ h, L.load h ≤ K)
    (mass : e*K + Fintype.card (Σ p, Fin (len p)) ≤
      Fintype.card {j : Fin r // E j} + ∑ h, L.load h) :
    ∃ fill : (Σ h : Fin e, Fin (K-L.load h)) ↪ {j : Fin r // E j},
      ∀ j, (fill j).val ∉ Set.range L.label := by
  classical
  let A := Σ p, Fin (len p)
  let Ext := {j : Fin r // E j}
  let label : A ↪ Ext := ⟨fun u => ⟨L.label u,hE u⟩,
    fun _ _ he => L.label.injective (congrArg Subtype.val he)⟩
  let S := Set.range label
  let U := ↥(Sᶜ : Set Ext)
  let _ : Fintype U := Fintype.ofFinite _
  let eqv : A ⊕ U ≃ Ext :=
    (Equiv.sumCongr (Equiv.ofInjective label label.injective) (Equiv.refl U)).trans
      (Equiv.Set.sumCompl S)
  have hs := Fintype.card_congr eqv
  rw [Fintype.card_sum] at hs
  have ht : (∑ h : Fin e, (K-L.load h)) + (∑ h, L.load h) = e*K := by
    rw [← Finset.sum_add_distrib]
    simp only [Nat.sub_add_cancel (caps _),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul]
  have fit : Fintype.card (Σ h : Fin e, Fin (K-L.load h)) ≤ Fintype.card U := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change e*K + Fintype.card A ≤ Fintype.card Ext + _ at mass
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le fit
  refine ⟨f.trans (Function.Embedding.subtype _),?_⟩
  intro j h
  obtain ⟨u,hu⟩ := h
  apply (f j).property
  refine ⟨u,?_⟩
  exact Subtype.ext hu

/-- Produce precisely the completed literal middle and evaluation lists.
Their common middle arrays need no new rank test: distinctness is
the hypothesis consumed by the checked moment-curve construction. -/
theorem completed_layout (L : Layout P len r e) (E : Fin r → Prop) [DecidablePred E]
    (hE : ∀ u, E (L.label u)) (K : ℕ) (caps : ∀ h, L.load h ≤ K)
    (mass : e*K + Fintype.card (Σ p, Fin (len p)) ≤
      Fintype.card {j : Fin r // E j} + ∑ h, L.load h) :
    Nonempty (Complete L E K) := by
  classical
  obtain ⟨fill,hfill⟩ := fill_available L E hE K caps mass
  let split (h : Fin e) : Fin K ≃ L.At h ⊕ Fin (K-L.load h) :=
    ((finCongr (Nat.add_sub_of_le (caps h))).symm.trans finSumFinEquiv.symm).trans
      (Equiv.sumCongr (L.slotEquiv h) (Equiv.refl _))
  let mm (h : Fin e) : L.At h ⊕ Fin (K-L.load h) → Fin r :=
    Sum.elim (fun t => L.mid t.val) (fun j => (fill ⟨h,j⟩).val)
  let vv (h : Fin e) : L.At h ⊕ Fin (K-L.load h) → Fin r :=
    Sum.elim (fun t => L.ev t.val) (fun j => (fill ⟨h,j⟩).val)
  refine ⟨⟨fun q => mm q.1 (split q.1 q.2),fun q => vv q.1 (split q.1 q.2),
    ?_,?_,?_,?_,?_⟩⟩
  · intro h i j he
    apply (split h).injective
    change mm h (split h i) = mm h (split h j) at he
    generalize hi : split h i = x at he ⊢
    generalize hj : split h j = y at he ⊢
    cases x with
    | inl t =>
      cases y with
      | inl u =>
        exact congrArg Sum.inl ((L.middleEmbedding h).injective he)
      | inr j =>
        exact False.elim (hfill ⟨h,j⟩ ⟨⟨t.val.1,t.val.2.2.val⟩,he⟩)
    | inr i =>
      cases y with
      | inl t =>
        exact False.elim (hfill ⟨h,i⟩ ⟨⟨t.val.1,t.val.2.2.val⟩,he.symm⟩)
      | inr j =>
        have hs : (⟨h,i⟩ : Σ h, Fin (K-L.load h)) = ⟨h,j⟩ :=
          fill.injective (Subtype.ext he)
        exact congrArg Sum.inr (eq_of_heq ((Sigma.mk.inj_iff.mp hs).2))
  · rintro ⟨h,j⟩
    change E (mm h (split h j))
    cases split h j with
    | inl t => exact hE _
    | inr u => exact (fill ⟨h,u⟩).property
  · rintro ⟨h,j⟩
    change E (vv h (split h j))
    cases split h j with
    | inl t => exact hE _
    | inr u => exact (fill ⟨h,u⟩).property
  · rintro ⟨h,i⟩ ⟨j,k⟩ he
    change vv h (split h i) = vv j (split j k) at he
    generalize hi : split h i = x at he
    generalize hj : split j k = y at he
    cases x with
    | inl t =>
      cases y with
      | inl u => exact t.property.symm.trans ((L.ev_consistent t.val u.val he).trans u.property)
      | inr u => exact False.elim (hfill ⟨j,u⟩ ⟨⟨t.val.1,t.val.2.1⟩,he⟩)
    | inr t =>
      cases y with
      | inl u => exact False.elim (hfill ⟨h,t⟩ ⟨⟨u.val.1,u.val.2.1⟩,he.symm⟩)
      | inr u => exact congrArg Sigma.fst (fill.injective (Subtype.ext he))
  · rintro ⟨h,j⟩
    change mm h (split h j) = vv h (split h j) ∨
      ∃ t : L.Ticket, mm h (split h j) = L.mid t ∧ vv h (split h j) = L.ev t
    cases split h j with
    | inl t => exact Or.inr ⟨t.val,rfl,rfl⟩
    | inr u => exact Or.inl rfl

#print axioms fill_available
#print axioms completed_layout
end
end RectangularH3.SmallWide.Near132
