import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact carry-free extraction for modular linear-algebra receipts.
The computation can use one natural multiplication. The theorem
proves it is the literal dot product, without trusting a native oracle. -/
namespace RectangularH3.FortyEight.SmallWide
open scoped BigOperators

def fanRadixWord264 {n : ℕ} (b : ℕ) (a : Fin n → ℕ) :=
  ∑ i, a i * b^i.val

theorem fan_radix_middle264 {n b K t : ℕ} (hb : 0 < b) (hcap : n*n*K*K < b)
    (a c : Fin n → ℕ) (ha : ∀ i, a i ≤ K) (hc : ∀ j, c j ≤ K) :
    (fanRadixWord264 b a * fanRadixWord264 b c / b^t) % b =
      ∑ i : Fin n, ∑ j : Fin n, if i.val+j.val=t then a i*c j else 0 := by
  classical
  let I := Fin n × Fin n
  let d (i : I) := i.1.val+i.2.val
  let v (i : I) := a i.1*c i.2
  let low := ∑ i : I, if d i<t then v i*b^d i else 0
  let mid := ∑ i : I, if d i=t then v i else 0
  let hi := ∑ i : I, if t<d i then v i*b^(d i-(t+1)) else 0
  have hv (i : I) : v i ≤ K*K := Nat.mul_le_mul (ha i.1) (hc i.2)
  have hm : mid < b := by
    apply lt_of_le_of_lt _ hcap
    apply le_trans (Finset.sum_le_sum (g := fun _ : I => K*K) ?_)
    · simp [I, Nat.mul_assoc]
    · intro i _
      split_ifs
      · exact hv i
      · exact Nat.zero_le _
  have hl : low < b^t := by
    by_cases ht : t=0
    · simp [low,ht]
    · have ht' : t-1+1=t := by omega
      have hstep : low ≤ (n*n*K*K)*b^(t-1) := by
        apply le_trans (Finset.sum_le_sum (g := fun _:I => (K*K)*b^(t-1)) ?_)
        · simp [I, Nat.mul_assoc]
        · intro i _
          split_ifs with hi'
          · exact Nat.mul_le_mul (hv i) (Nat.pow_le_pow_right hb (by omega))
          · exact Nat.zero_le _
      apply hstep.trans_lt
      nth_rw 2 [← ht']
      rw [pow_succ,mul_comm (b^(t-1)) b]
      exact Nat.mul_lt_mul_of_pos_right hcap (pow_pos hb _)
  have hsum : fanRadixWord264 b a * fanRadixWord264 b c = low + b^t*mid + b^(t+1)*hi := by
    unfold fanRadixWord264
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← (Fintype.sum_prod_type
      (fun i : I => a i.1 * b^i.1.val * (c i.2 * b^i.2.val)))]
    simp only [low,mid,hi,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (a i.1 * b^i.1.val) * (c i.2 * b^i.2.val) =
      (if d i<t then v i*b^d i else 0) +
        b^t*(if d i=t then v i else 0) +
        b^(t+1)*(if t<d i then v i*b^(d i-(t+1)) else 0)
    have he : (a i.1*b^i.1.val)*(c i.2*b^i.2.val) = v i*b^d i := by
      simp only [d,v,pow_add]
      ring
    rw [he]
    rcases lt_trichotomy (d i) t with h|h|h
    · simp [h,h.ne,not_lt_of_gt h]
    · simp [h,mul_comm]
    · simp only [not_lt_of_gt h, if_false,h.ne.symm,if_true,h,mul_zero,zero_add]
      have hh : (t+1)+(d i-(t+1))=d i := by omega
      calc
        v i*b^d i = v i*(b^(t+1)*b^(d i-(t+1))) := by rw [← pow_add,hh]
        _ = _ := by ring
  rw [hsum,pow_succ,mul_assoc,Nat.add_mul_div_left _ _ (pow_pos hb _),
    Nat.add_mul_div_left _ _ (pow_pos hb _),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
  exact Fintype.sum_prod_type (fun i : I => if d i=t then v i else 0)

theorem fan_radix_dot264 {n b K : ℕ} (hb : 0 < b) (hcap : n*n*K*K < b)
    (a c : Fin n → ℕ) (ha : ∀ i, a i ≤ K) (hc : ∀ j, c j ≤ K) :
    (fanRadixWord264 b a * fanRadixWord264 b (fun j => c j.rev) / b^(n-1)) % b =
      ∑ i, a i*c i := by
  rw [fan_radix_middle264 hb hcap a (fun j => c j.rev) ha (fun j => hc j.rev)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i.rev]
  · have hh : i.val+i.rev.val=n-1 := by
      rw [Fin.val_rev]
      have hl := i.isLt
      omega
    simp only [if_pos hh,Fin.rev_rev]
  · intro j _ hj
    have hj' : j.val ≠ i.rev.val := fun h => hj (Fin.ext h)
    have hl : i.val+j.val≠n-1 := by
      rw [Fin.val_rev] at hj'
      have ht := i.isLt
      omega
    simp [hl]
  · simp

#print axioms fan_radix_dot264
end RectangularH3.FortyEight.SmallWide
