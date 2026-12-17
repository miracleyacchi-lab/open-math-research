import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite averages over ordered distinct columns in FORTYEIGHT §3.
All equalities are in an ordered field, without sampling or rounding. -/
namespace RectangularH3.FortyEight
open scoped BigOperators
noncomputable section

abbrev OrderedOwners133 (n b : ℕ) := Fin n ↪ Fin b

theorem ordered_owner_card133 (n b : ℕ) :
    Fintype.card (OrderedOwners133 n b) = b.descFactorial n := by
  simp [OrderedOwners133]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {n b : ℕ}

def ownerSampleMean133 (f : OrderedOwners133 n b → K) : K :=
  (∑ e, f e) / (Fintype.card (OrderedOwners133 n b) : K)

def cutsAt133 (h : Fin b → K) (e : OrderedOwners133 n b) : K :=
  ∑ i : Fin n, h (e i)

private def slotCount133 (i : Fin n) (j : Fin b) : K :=
  ∑ e : OrderedOwners133 n b, if e i = j then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem slot_count_eq133 (i : Fin n) (j k : Fin b) :
    slotCount133 (K := K) i j = slotCount133 i k := by
  let E : OrderedOwners133 n b ≃ OrderedOwners133 n b :=
    Equiv.embeddingCongr (Equiv.refl _) (Equiv.swap j k)
  calc
    _ = ∑ e : OrderedOwners133 n b, if E e i = k then (1:K) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      have h : E e i = k ↔ e i = j := by
        change Equiv.swap j k (e i) = k ↔ e i = j
        exact ⟨fun h => (Equiv.swap j k).injective (h.trans (Equiv.swap_apply_left j k).symm),
          fun h => (congrArg (Equiv.swap j k) h).trans (Equiv.swap_apply_left j k)⟩
      simp [h]
    _ = _ := E.sum_comp (fun e => if e i = k then (1:K) else 0)

private theorem slot_count_uniform133 (hb : 0 < b) (i : Fin n) (j : Fin b) :
    slotCount133 (K := K) i j = (Fintype.card (OrderedOwners133 n b) : K) / b := by
  have h (k : Fin b) := slot_count_eq133 (K := K) i k j
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')).mpr
  calc
    _ = ∑ k : Fin b, slotCount133 (K := K) i k := by simp [h,mul_comm]
    _ = _ := by
      simp only [slotCount133]
      rw [Finset.sum_comm]
      simp

private theorem slot_sum133 (hb : 0 < b) (i : Fin n) (h : Fin b → K) :
    (∑ e : OrderedOwners133 n b, h (e i)) =
      ((Fintype.card (OrderedOwners133 n b) : K) / b) * ∑ j, h j := by
  calc
    _ = ∑ e : OrderedOwners133 n b, ∑ j : Fin b, (if e i = j then 1 else 0) * h j := by
      simp [ite_mul]
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      exact congrArg (fun x => x * h j) (slot_count_uniform133 hb i j)

theorem sample_count_pos133 (hnb : n ≤ b) :
    0 < Fintype.card (OrderedOwners133 n b) := by
  let e : OrderedOwners133 n b :=
    ⟨Fin.castLE hnb, fun _ _ h => Fin.ext (congrArg (fun x : Fin b => x.val) h)⟩
  exact Fintype.card_pos_iff.mpr ⟨e⟩

/-- Expected sum of the cut dimensions is exactly nH/b, although the
positions are not sampled independently after conditioning. -/
theorem cut_mean133 (hb : 0 < b) (hnb : n ≤ b) (h : Fin b → K) :
    ownerSampleMean133 (fun e => cutsAt133 (n := n) h e) =
      ((n : K) / b) * ∑ j, h j := by
  have hb' : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc : (Fintype.card (OrderedOwners133 n b) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sample_count_pos133 hnb).ne'
  unfold ownerSampleMean133 cutsAt133
  rw [Finset.sum_comm]
  simp_rw [slot_sum133 hb]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

def omittedSupported133 {I : Type*} (support : Finset I) (owner : I → Fin b)
    (e : OrderedOwners133 n b) : ℕ := by
  classical
  exact (support.filter (fun l => owner l ∈ Set.range e)).card

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem omit_as_sum133 {I : Type*} (support : Finset I) (owner : I → Fin b)
    (e : OrderedOwners133 n b) :
    (omittedSupported133 support owner e : K) =
      ∑ i : Fin n, ∑ l ∈ support, if e i = owner l then 1 else 0 := by
  classical
  unfold omittedSupported133
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_comm]
  simp only [Nat.cast_one]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : owner l ∈ Set.range e
  · obtain ⟨i,hi⟩ := h
    have he (j : Fin n) : e j = owner l ↔ j = i := ⟨fun hj => e.injective (hj.trans hi.symm),
      fun hj => (congrArg e hj).trans hi⟩
    simp [he,show owner l ∈ Set.range e from ⟨i,hi⟩]
  · have he (i : Fin n) : ¬e i = owner l := fun hi => h ⟨i,hi⟩
    simp [h,he]

/-- The omitted count is an actual union count, not an independent sum
of owner events. A fixed supported label is omitted with frequency n/b. -/
theorem supported_omission_mean133 {I : Type*} (hb : 0 < b) (hnb : n ≤ b)
    (support : Finset I) (owner : I → Fin b) :
    ownerSampleMean133 (fun e : OrderedOwners133 n b => (omittedSupported133 support owner e : K)) =
      ((n : K) / b) * (support.card : K) := by
  classical
  let h : Fin b → K := fun j => ∑ l ∈ support, if j = owner l then 1 else 0
  have ht : (∑ j, h j) = (support.card : K) := by
    simp only [h]
    rw [Finset.sum_comm]
    simp
  have he (e : OrderedOwners133 n b) : (omittedSupported133 support owner e : K) = cutsAt133 h e :=
    omit_as_sum133 support owner e
  simp_rw [he,cut_mean133 hb hnb,ht]

#print axioms ordered_owner_card133
#print axioms cut_mean133
#print axioms supported_omission_mean133
end
end RectangularH3.FortyEight
