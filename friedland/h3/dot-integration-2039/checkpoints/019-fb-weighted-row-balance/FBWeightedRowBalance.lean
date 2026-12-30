import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Exact finite weighted row-permutation balancing, independent of all H3 objects.
The actual AppendixR plan uses weights 0,1,d for mutually disjoint U/V labels.
This theorem never assumes genericity, a Hall oracle, a search result, or an extra axiom. -/
namespace RectangularH3.DotFBWeighted
open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

private def load (w : I → J → ℕ) (p : I → Equiv.Perm J) (x : J) : ℕ :=
  ∑ i, w i (p i x)

private def energy (w : I → J → ℕ) (p : I → Equiv.Perm J) : ℕ :=
  ∑ x, (load w p x)^2

/-- Every bounded weighted matrix has a choice of genuine permutations, one per row,
whose column totals differ by at most the largest entry. -/
theorem exists_balanced (w : I → J → ℕ) (d : ℕ) (hw : ∀ i x, w i x ≤ d) :
    ∃ p : I → Equiv.Perm J, ∀ x y, (∑ i, w i (p i x)) ≤ (∑ i, w i (p i y)) + d := by
  classical
  let P : ℕ → Prop := fun n => ∃ p : I → Equiv.Perm J, energy w p = n
  have hex : ∃ n, P n := ⟨energy w (fun _ => Equiv.refl J), ⟨fun _ => Equiv.refl J, rfl⟩⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  refine ⟨p, ?_⟩
  intro x y
  change load w p x ≤ load w p y + d
  by_contra hxy0
  have hxy : x ≠ y := by
    intro e
    subst y
    exact hxy0 (Nat.le_add_right _ _)
  have hi : ∃ i, w i (p i y) < w i (p i x) := by
    by_contra hn
    have hn' : ∀ i, w i (p i x) ≤ w i (p i y) := fun i => le_of_not_gt (fun z => hn ⟨i, z⟩)
    exact hxy0 ((Finset.sum_le_sum (fun i _ => hn' i)).trans (Nat.le_add_right _ _))
  obtain ⟨i, hi⟩ := hi
  let q : I → Equiv.Perm J := fun k => if k = i then (Equiv.swap x y).trans (p k) else p k
  have hq_other (z : J) :
      (∑ k ∈ Finset.univ.erase i, w k (q k z)) =
      (∑ k ∈ Finset.univ.erase i, w k (p k z)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    simp [q, hne]
  have hqx : w i (q i x) = w i (p i y) := by simp [q, Equiv.trans_apply]
  have hqy : w i (q i y) = w i (p i x) := by simp [q, Equiv.trans_apply]
  have hx : load w q x + w i (p i x) = load w p x + w i (p i y) := by
    unfold load
    have u := Finset.sum_erase_add (s := Finset.univ) (f := fun k => w k (q k x)) (Finset.mem_univ i)
    have v := Finset.sum_erase_add (s := Finset.univ) (f := fun k => w k (p k x)) (Finset.mem_univ i)
    rw [hq_other x, hqx] at u
    omega
  have hy : load w q y + w i (p i y) = load w p y + w i (p i x) := by
    unfold load
    have u := Finset.sum_erase_add (s := Finset.univ) (f := fun k => w k (q k y)) (Finset.mem_univ i)
    have v := Finset.sum_erase_add (s := Finset.univ) (f := fun k => w k (p k y)) (Finset.mem_univ i)
    rw [hq_other y, hqy] at u
    omega
  have hz (z : J) (zx : z ≠ x) (zy : z ≠ y) : load w q z = load w p z := by
    unfold load
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k = i
    · subst k
      simp [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne zx zy]
    · simp [q, hki]
  let δ := w i (p i x) - w i (p i y)
  have hδ : 0 < δ := by dsimp [δ]; omega
  have hδd : δ ≤ d := (Nat.sub_le _ _).trans (hw _ _)
  have hx' : load w q x + δ = load w p x := by dsimp [δ]; omega
  have hy' : load w q y = load w p y + δ := by dsimp [δ]; omega
  have hlt : load w p y < load w q x := by omega
  have hm := Nat.mul_lt_mul_of_pos_right hlt hδ
  have hsq : (load w q x)^2 + (load w q y)^2 < (load w p x)^2 + (load w p y)^2 := by
    rw [hy', ← hx']
    nlinarith only [hm]
  let s : Finset J := Finset.univ.erase x
  have hy_mem : y ∈ s := by simp [s, Ne.symm hxy]
  have hrest : (∑ z ∈ s.erase y, (load w q z)^2) =
      (∑ z ∈ s.erase y, (load w p z)^2) := by
    apply Finset.sum_congr rfl
    intro z hzmem
    have hzy := (Finset.mem_erase.mp hzmem).1
    have hzx := (Finset.mem_erase.mp (Finset.mem_erase.mp hzmem).2).1
    rw [hz z hzx hzy]
  have hE : energy w q < energy w p := by
    unfold energy
    have u := Finset.sum_erase_add (s := s) (f := fun z => (load w q z)^2) hy_mem
    have v := Finset.sum_erase_add (s := s) (f := fun z => (load w p z)^2) hy_mem
    have u' := Finset.sum_erase_add (s := Finset.univ) (f := fun z => (load w q z)^2) (Finset.mem_univ x)
    have v' := Finset.sum_erase_add (s := Finset.univ) (f := fun z => (load w p z)^2) (Finset.mem_univ x)
    change _ + (load w q x)^2 = _ at u'
    change _ + (load w p x)^2 = _ at v'
    change (∑ z ∈ s, (load w q z)^2) + (load w q x)^2 = _ at u'
    change (∑ z ∈ s, (load w p z)^2) + (load w p x)^2 = _ at v'
    omega
  have hmin := Nat.find_min' hex (show P (energy w q) from ⟨q, rfl⟩)
  have hmin' : energy w p ≤ energy w q := by rw [hp]; exact hmin
  exact (not_lt_of_ge hmin') hE

/-- The balanced load lemma has this exact sufficient all-column floor budget. -/
theorem exists_floor (w : I → J → ℕ) (d T : ℕ) (hd : 1 ≤ d)
    (hJ : 1 ≤ Fintype.card J) (hw : ∀ i x, w i x ≤ d)
    (budget : Fintype.card J * T + (Fintype.card J - 1) * (d - 1) ≤ ∑ i, ∑ x, w i x) :
    ∃ p : I → Equiv.Perm J, ∀ x, T ≤ ∑ i, w i (p i x) := by
  classical
  obtain ⟨p, h⟩ := exists_balanced w d hw
  refine ⟨p, ?_⟩
  have htotal : (∑ x, load w p x) = ∑ i, ∑ x, w i x := by
    unfold load
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp (p i) (w i)
  intro y
  change T ≤ load w p y
  by_contra hy
  have hT : 1 ≤ T := by omega
  have hy' : load w p y ≤ T - 1 := by omega
  have hx : ∀ x, load w p x ≤ T - 1 + d := fun x => (h x y).trans (Nat.add_le_add_right hy' d)
  have hr : (∑ x ∈ Finset.univ.erase y, load w p x) ≤
      (Fintype.card J - 1) * (T - 1 + d) := by
    calc
      (∑ x ∈ Finset.univ.erase y, load w p x) ≤ ∑ _x ∈ Finset.univ.erase y, (T - 1 + d) :=
        Finset.sum_le_sum (fun x _ => hx x)
      _ = _ := by simp
  have hsplit := Finset.sum_erase_add (s := Finset.univ) (f := fun x => load w p x) (Finset.mem_univ y)
  have hid : (Fintype.card J - 1) * (T - 1 + d) + (T - 1) + 1 =
      Fintype.card J * T + (Fintype.card J - 1) * (d - 1) := by
    rw [show T - 1 + d = T + (d - 1) by omega, Nat.mul_add]
    calc
      _ = ((Fintype.card J - 1) * T + T) + (Fintype.card J - 1) * (d - 1) := by omega
      _ = (Fintype.card J - 1 + 1) * T + (Fintype.card J - 1) * (d - 1) := by rw [Nat.add_mul]; simp
      _ = _ := by rw [Nat.sub_add_cancel hJ]
  omega

end RectangularH3.DotFBWeighted
#print axioms RectangularH3.DotFBWeighted.exists_balanced
#print axioms RectangularH3.DotFBWeighted.exists_floor
