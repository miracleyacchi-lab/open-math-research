import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Quotas with forbidden within-part edges (G59 §3)

Make consecutive positions for each part, then join positions h and h+r.
Every part has length ≤r, so the endpoints necessarily lie in distinct
parts. All occurrence tokens are used exactly once.
-/
namespace RectangularH3.ShortEdges
open scoped BigOperators

def before {n : Nat} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (· < i)

def prefixSize {n : Nat} (q : Fin n → Nat) (i : Fin n) : Nat :=
  ∑ j ∈ before i, q j

theorem prefix_le_of_lt {n : Nat} (q : Fin n → Nat) {i j : Fin n}
    (hij : i < j) : prefixSize q i + q i ≤ prefixSize q j := by
  have hi : i ∉ before i := by simp [before]
  have hin : insert i (before i) ⊆ before j := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      simpa [before] using hij
    · have hx' : x < i := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'.trans hij⟩
  have h := Finset.sum_le_sum_of_subset (f:=q) hin
  simpa only [Finset.sum_insert hi,add_comm,prefixSize] using h

theorem prefix_end {n : Nat} (q : Fin n → Nat) (i : Fin n) :
    prefixSize q i + q i ≤ ∑ j, q j := by
  have hi : i ∉ before i := by simp [before]
  have h := Finset.sum_le_sum_of_subset (f:=q)
    (show insert i (before i) ⊆ Finset.univ from Finset.subset_univ _)
  simpa only [Finset.sum_insert hi,add_comm,prefixSize] using h

def place {n : Nat} (q : Fin n → Nat) (x : Σ i, Fin (q i)) :
    Fin (∑ i,q i) :=
  ⟨prefixSize q x.1+x.2.val,lt_of_lt_of_le
    (Nat.add_lt_add_left x.2.isLt _) (prefix_end q x.1)⟩

theorem place_injective {n : Nat} (q : Fin n → Nat) : Function.Injective (place q) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have hv := congrArg Fin.val h
  change prefixSize q i+k.val=prefixSize q j+l.val at hv
  have hlt (h : i<j) : prefixSize q i+k.val < prefixSize q j+l.val :=
    lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _)
      ((prefix_le_of_lt q h).trans (Nat.le_add_right _ _))
  have hgt (h : j<i) : prefixSize q j+l.val < prefixSize q i+k.val :=
    lt_of_lt_of_le (Nat.add_lt_add_left l.isLt _)
      ((prefix_le_of_lt q h).trans (Nat.le_add_right _ _))
  have hi : i=j := by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((ne_of_lt (hlt h)) hv)
    · exact h
    · exact False.elim ((ne_of_lt (hgt h)) hv.symm)
  subst j
  have hk : k=l := Fin.ext (by omega)
  subst l
  rfl

noncomputable def grouped {n : Nat} (q : Fin n → Nat) :
    (Σ i, Fin (q i)) ≃ Fin (∑ i,q i) := by
  classical
  apply Equiv.ofBijective (place q)
  apply (Fintype.bijective_iff_injective_and_card _).2
  exact ⟨place_injective q,by simp [Fintype.card_sigma]⟩

/-- Every occurrence is used once. The quantified inequality applies to
both endpoints of every one of the `r` edges; no internal edge is allowed. -/
theorem pairing {n r : Nat} (q : Fin n → Nat) (hs : (∑ i,q i)=r+r)
    (hq : ∀ i, q i ≤ r) :
    ∃ f : Fin r ⊕ Fin r ≃ (Σ i, Fin (q i)),
      ∀ k : Fin r, (f (Sum.inl k)).1 ≠ (f (Sum.inr k)).1 := by
  classical
  let f : Fin r ⊕ Fin r ≃ (Σ i, Fin (q i)) :=
    finSumFinEquiv.trans ((finCongr hs.symm).trans (grouped q).symm)
  refine ⟨f,?_⟩
  intro k hi
  let x := f (Sum.inl k)
  let y := f (Sum.inr k)
  have hx : (place q x).val=k.val := by
    change ((grouped q) (f (.inl k))).val=k.val
    simp [f, finCongr]
  have hy : (place q y).val=r+k.val := by
    change ((grouped q) (f (.inr k))).val=r+k.val
    simp [f, finCongr, Nat.add_comm]
  change x.1 = y.1 at hi
  change prefixSize q x.1 + x.2.val = k.val at hx
  change prefixSize q y.1 + y.2.val = r+k.val at hy
  have hpre := congrArg (prefixSize q) hi
  have hyq : y.2.val < r := y.2.isLt.trans_le (hq _)
  omega

#print axioms pairing
end RectangularH3.ShortEdges
