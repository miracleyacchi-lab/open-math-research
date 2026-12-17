import NearToken131
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-! A token is an occurrence, not a numeric value. A subset selects
physical token labels once each, even when later packets repeat weights. -/
namespace RectangularH3.SmallWide.Near131
open Finset

def Covers {I : Type*} (S : Finset I) (w : I → ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n+2 ≤ ∑ i ∈ S, w i →
    ∃ T : Finset I, T ⊆ S ∧ ∑ i ∈ T, w i = n

theorem Covers.addCoin {I : Type*} [DecidableEq I]
    {S : Finset I} {w : I → ℕ} {i : I}
    (hc : Covers S w) (hi : i ∉ S) (hw : w i + 3 ≤ ∑ j ∈ S, w j) :
    Covers (insert i S) w := by
  intro n hn hcap
  rw [Finset.sum_insert hi] at hcap
  by_cases h : n+2 ≤ ∑ j ∈ S, w j
  · obtain ⟨T,hT,hpaid⟩ := hc n hn h
    exact ⟨T,hT.trans (Finset.subset_insert _ _),hpaid⟩
  · have hv : 2 ≤ n-w i := by omega
    obtain ⟨T,hT,hpaid⟩ := hc (n-w i) hv (by omega)
    have hnot : i ∉ T := fun hmem => hi (hT hmem)
    refine ⟨insert i T,Finset.insert_subset_insert i hT,?_⟩
    rw [Finset.sum_insert hnot,hpaid]
    omega

theorem small_initial : Covers (Finset.Icc 2 4) id := by
  have h : Finset.Icc 2 4 = ({2,3,4} : Finset ℕ) := by decide
  intro n hn hcap
  rw [h] at hcap ⊢
  have hsum : (∑ i ∈ ({2,3,4} : Finset ℕ), id i) = 9 := by decide
  rw [hsum] at hcap
  have hmax : n ≤ 7 := by omega
  interval_cases n
  · exact ⟨{2}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{4}, by decide, by decide⟩
  · exact ⟨{2,3}, by decide, by decide⟩
  · exact ⟨{2,4}, by decide, by decide⟩
  · exact ⟨{3,4}, by decide, by decide⟩

theorem initial_interval (n : ℕ) :
    Covers (Finset.Icc 2 (n+4)) id ∧ n+9 ≤ ∑ i ∈ Finset.Icc 2 (n+4), i := by
  induction n with
  | zero => exact ⟨small_initial, by decide⟩
  | succ n ih =>
    have hinc : Finset.Icc 2 (n+1+4) =
        insert (n+5) (Finset.Icc 2 (n+4)) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    have hnot : n+5 ∉ Finset.Icc 2 (n+4) := by
      simp only [Finset.mem_Icc]
      omega
    have hroom : id (n+5)+3 ≤ ∑ i ∈ Finset.Icc 2 (n+4), id i := by
      have hm := ih.2
      change n+5+3 ≤ ∑ i ∈ Finset.Icc 2 (n+4), i
      omega
    rw [hinc]
    refine ⟨ih.1.addCoin hnot hroom,?_⟩
    rw [Finset.sum_insert hnot]
    omega

theorem initial_tokens {d : ℕ} (hd : 2 ≤ d) :
    Covers (Finset.univ : Finset (Bool × Fin d)) (initialWeight d) ∧
      3*d+3 ≤ ∑ i : Bool × Fin d, initialWeight d i := by
  let e : Bool × Fin d ↪ ℕ := ⟨initialWeight d,initialWeight_injective d⟩
  have hr : Finset.univ.map e = Finset.Icc 2 (2*d+1) := by
    ext x
    rw [Finset.mem_map]
    simp only [Finset.mem_univ,true_and]
    exact (initialWeight_range x).symm
  have hint : 2*d-3+4 = 2*d+1 := by omega
  have h := initial_interval (2*d-3)
  rw [hint] at h
  have hsum : (∑ x ∈ Finset.Icc 2 (2*d+1), id x) =
      ∑ i : Bool × Fin d, initialWeight d i := by
    rw [← hr,Finset.sum_map]
    rfl
  refine ⟨?_,?_⟩
  · intro n hn hcap
    rw [← hsum] at hcap
    obtain ⟨S,hS,hpaid⟩ := h.1 n hn hcap
    rw [← hr] at hS
    obtain ⟨T,hT,hm⟩ := Finset.subset_map_iff.mp hS
    refine ⟨T,hT,?_⟩
    rw [hm,Finset.sum_map] at hpaid
    exact hpaid
  · rw [← hsum]
    have hlast : 2*d+1 ∈ Finset.Icc 2 (2*d+1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsecond : 2*d ∈ Finset.Icc 2 (2*d+1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hp : ({2*d,2*d+1} : Finset ℕ) ⊆ Finset.Icc 2 (2*d+1) :=
      Finset.insert_subset_iff.mpr ⟨hsecond,Finset.singleton_subset_iff.mpr hlast⟩
    have hm := Finset.sum_le_sum_of_subset (f := id) hp
    rw [Finset.sum_insert (by simp),Finset.sum_singleton] at hm
    change 2*d+(2*d+1) ≤ _ at hm
    omega

/-- The distinguished two packets seed the whole interval of split
budgets. All remaining genuine token occurrences can be added without
forming or enumerating masks. Their only input is the physical upper
weight bound 3*d. -/
theorem extend_packets {I : Type*} [DecidableEq I]
    (d : ℕ) {S X : Finset I} {w : I → ℕ} (hS : Covers S w)
    (hsize : 3*d+3 ≤ ∑ i ∈ S, w i)
    (hdis : Disjoint S X) (hbound : ∀ i ∈ X, w i ≤ 3*d) :
    Covers (S ∪ X) w := by
  induction X using Finset.induction_on with
  | empty => simpa using hS
  | @insert j X hj ih =>
    have hdX : Disjoint S X := hdis.mono_right (Finset.subset_insert _ _)
    have hX : ∀ i ∈ X, w i ≤ 3*d := fun i hi => hbound i (Finset.mem_insert_of_mem hi)
    have hnot : j ∉ S ∪ X := by
      intro hg
      rcases Finset.mem_union.mp hg with hu | hu
      · exact Finset.disjoint_left.mp hdis hu (Finset.mem_insert_self _ _)
      · exact hj hu
    rw [Finset.union_insert]
    apply (ih hdX hX).addCoin hnot
    have hmon := Finset.sum_le_sum_of_subset (f := w)
      (Finset.subset_union_left : S ⊆ S ∪ X)
    have htop := hbound j (Finset.mem_insert_self _ _)
    omega

#print axioms Covers.addCoin
#print axioms initial_interval
#print axioms initial_tokens
#print axioms extend_packets
end RectangularH3.SmallWide.Near131
