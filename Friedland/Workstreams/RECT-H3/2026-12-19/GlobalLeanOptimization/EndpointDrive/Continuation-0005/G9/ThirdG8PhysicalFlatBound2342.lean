import ThirdG8GuardedCharges2342
import ThirdG8ActualRankSum2342
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.ThirdG9
open Matrix Module
open scoped BigOperators
variable {K I J P B : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P] [DecidableEq P] {s : ℕ}
variable [DecidableEq B] (part : ℕ → B) (sel : ℕ → Prop)

def g8BlockLater2342 (i : Fin s) : ℕ :=
  (Finset.univ.filter fun j => i < j ∧ part i.val = part j.val).card

def g8RawOrdinaryDemand2342 [DecidablePred sel] (s : ℕ) : ℕ :=
  s + ∑ i : Fin s, if sel i.val then 2*g8BlockLater2342 part i else 0

/-- In the no-discount range the complete literal ordinary edge count is
paid. No local rank-recursion hypothesis is passed: it comes from the
same guarded physical roster. -/
theorem g8_guarded_flat_ordinary2342 [DecidablePred sel]
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (X : Fin s → I → K) (Y : Fin s → J → K) (cost : Fin s → ℕ)
    (h : G8GuardedLedger2342 M row col part sel X Y cost)
    (hFlat : ∀ i,
      2 * (Finset.univ.filter fun j : Fin s => part i.val = part j.val).card ≤ Fintype.card P + 1) :
    g8RawOrdinaryDemand2342 part sel s ≤ ∑ i, cost i := by
  classical
  let u := fun i => donorFirstCoords M col (X i)
  let v := fun i => donorSecondCoords M row col (Y i)
  let g (i : Fin s) := g8ActualGain2342 part sel u v i
  let p (i : Fin s) := g8ActualPrefixRank2342 part sel u v i
  let later (i : Fin s) := g8BlockLater2342 part i
  have hg (i) : g i ≤ 2 := by
    dsimp [g,g8ActualGain2342]
    split_ifs <;> omega
  have hc (i) := g8_guarded_ledger_charge2342 M row col part sel X Y cost h i
  have hp (i) : p i = ∑ j, if j < i ∧ part j.val = part i.val ∧ sel j.val then g j else 0 := by
    exact g8_original_prefix_rank_sum2342 part sel u v i
  have hSum : (∑ i, p i) = ∑ i, if sel i.val then g i * later i else 0 := by
    simp_rw [hp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : sel i.val
    · simp only [hi,and_true,if_pos]
      rw [← Finset.sum_filter]
      simp [later,g8BlockLater2342,Nat.mul_comm]
    · simp [hi]
  have hAvail (i : Fin s) : p i + 2*later i + 1 ≤ Fintype.card P := by
    let prev : Finset (Fin s) := Finset.univ.filter (fun j => j < i ∧ part j.val = part i.val)
    let next : Finset (Fin s) := Finset.univ.filter (fun j => i < j ∧ part i.val = part j.val)
    let all : Finset (Fin s) := Finset.univ.filter (fun j => part i.val = part j.val)
    have hUpper : p i ≤ 2*prev.card := by
      rw [hp]
      calc
        _ ≤ ∑ j, if j < i ∧ part j.val = part i.val then 2 else 0 := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hji : j < i ∧ part j.val = part i.val
          · simp only [hji.1,hji.2,true_and,if_true]
            split_ifs <;> omega
          · have hn : ¬(j < i ∧ part j.val = part i.val ∧ sel j.val) :=
              fun hh => hji ⟨hh.1,hh.2.1⟩
            simp [hji,hn]
        _ = _ := by rw [← Finset.sum_filter]; simp [prev,Nat.mul_comm]
    have hDis : Disjoint prev next := by
      refine Finset.disjoint_left.mpr ?_
      intro j hj hn
      exact (not_lt_of_ge (le_of_lt ((Finset.mem_filter.mp hj).2.1))) ((Finset.mem_filter.mp hn).2.1)
    have hi : i ∉ prev ∪ next := by simp [prev,next]
    have hSub : insert i (prev ∪ next) ⊆ all := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [all]
      rcases Finset.mem_union.mp hj with hj | hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.2.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.2⟩
    have ht := Finset.card_le_card hSub
    rw [Finset.card_insert_of_notMem hi,Finset.card_union_of_disjoint hDis] at ht
    have hCap := hFlat i
    change 2*all.card ≤ Fintype.card P + 1 at hCap
    change p i + 2*next.card + 1 ≤ _
    omega
  have hStep (i : Fin s) :
      p i+1+(if sel i.val then 2*later i else 0) ≤
        cost i+(if sel i.val then g i*later i else 0) := by
    have hh := hc i
    change cost i = g8PhysicalCharge2342 (Fintype.card P) (p i) (g i) at hh
    rw [hh]
    have hav := hAvail i
    have hgi := hg i
    by_cases hsel : sel i.val
    · simp only [if_pos hsel]
      by_cases h0 : g i = 0
      · simp [g8PhysicalCharge2342,h0]; omega
      by_cases h1 : g i = 1
      · simp [g8PhysicalCharge2342,h1]; omega
      have h2 : g i = 2 := by omega
      simp [g8PhysicalCharge2342,h2]
    · simp only [if_neg hsel,add_zero]
      by_cases h0 : g i = 0
      · simp [g8PhysicalCharge2342,h0]; omega
      by_cases h1 : g i = 1
      · simp [g8PhysicalCharge2342,h1]; omega
      have h2 : g i = 2 := by omega
      simp [g8PhysicalCharge2342,h2]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hStep i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at hh
  rw [hSum] at hh
  change s+(∑ i, if sel i.val then 2*later i else 0) ≤ _
  omega

#print axioms g8_guarded_flat_ordinary2342
end RectangularH3.ThirdG9
