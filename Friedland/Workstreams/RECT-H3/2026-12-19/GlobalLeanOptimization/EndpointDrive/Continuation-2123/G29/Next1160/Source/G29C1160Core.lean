import G29KrylovTemporalBatch
import G29Small01Tail0
import G29C1160RowsAll
import G29C1160ObserverAll

namespace RectangularH3.Krylov.G29Temporal32At1128_01L
open RectangularH3.External.G29.Small01.Bank0 RectangularH3.Krylov Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 5000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private theorem foldl_range_sum (f : ℕ → ℕ) (k : ℕ) :
    (List.range k).foldl (fun s j => s+f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ, ih]
    rfl

private theorem rows_facts (hmatch : ∀ i : Fin remain, rowMass 16 (getRow i.val) =
    ∑ j, exactScaledNat i j * X j.val) (i : Fin remain) :
    (∑ j : Fin remain, exactScaledNat i j * X j.val) = getState i.val / B + 1009*getCarry i.val ∧
    getState i.val &&& stateMask = getState i.val ∧
    getCarry i.val &&& carryMask = getCarry i.val ∧
    getState i.val % B = getFirst i.val ∧
    getState i.val / lim = getLast i.val := by
  have hb : rowOK i.val = true :=
    List.all_eq_true.mp checked_rows _ (List.mem_range.mpr i.isLt)
  have h := of_decide_eq_true (show decide (_) = true from hb)
  rw [hmatch i] at h
  exact h

private theorem lane_state_mask : ∀ i : Fin 33, digit B stateMask i.val ≤ 1023 := by decide +kernel
private theorem lane_carry_mask : ∀ i : Fin 32, digit B carryMask i.val ≤ 2^22-1 := by decide +kernel
private theorem lane_obs_mask : ∀ i : Fin 32, digit B (stateMask%lim) i.val ≤ 1023 := by decide +kernel
private theorem observer_coeff_bound : ∀ j : Fin remain, getObs j.val ≤ 1008 := by decide +kernel
private theorem obs_size_bound : momentsPacked < B^32 := by decide +kernel
private theorem obs_carry_bound : observerCarry < B^32 := by decide +kernel

def at1128Initial (j : Fin remain) : ZMod 1009 := getFirst j.val
def at1160Last (j : Fin remain) : ZMod 1009 := getLast j.val
def observed32 (k : ℕ) : ZMod 1009 := digit B momentsPacked k
def at1128Observer (j : Fin remain) : ZMod 1009 := getObs j.val

/-- Thirty-two moments started at the archived time-1128 state of the actual left residue
of the fixed (0,1) physical recipe, not on an independent numeric matrix. -/
theorem next_thirty_two_actual_of_row_match (hmatch : ∀ i : Fin remain, rowMass 16 (getRow i.val) =
    ∑ j, exactScaledNat i j * X j.val) :
    at1160Last = (exactScaled^32).mulVec at1128Initial ∧
      ∀ k<32, observed32 k=moments exactScaled at1128Observer at1128Initial k := by
  have hcast := exactScaled_eq
  rw [← hcast]
  have hObs := of_decide_eq_true (show decide (_) = true from checked_observer)
  have h := temporal_batch_of_tapes (n:=remain) (m:=32) (start:=0)
    (by decide) exactScaledNat exactSupport
    (fun j => getState j.val) (fun j => getCarry j.val)
    (fun j => getObs j.val) momentsPacked observerCarry
    at1128Initial at1160Last observed32 exactScaledNat_bound exactScaledNat_zero
    observer_coeff_bound
    (fun j => Nat.mod_lt _ (by decide))
    (fun j => Nat.mod_lt _ (by decide))
    obs_size_bound obs_carry_bound
    (fun k hk j => lane_bound_of_mask (rows_facts hmatch j).2.1 (lane_state_mask ⟨k,by omega⟩))
    (fun k hk j => lane_bound_of_mask (rows_facts hmatch j).2.2.1 (lane_carry_mask ⟨k,hk⟩))
    (fun k hk => lane_bound_of_mask hObs.2.2 (lane_obs_mask ⟨k,hk⟩))
    (fun k hk => lane_bound_of_mask hObs.2.1 (lane_carry_mask ⟨k,hk⟩))
    (fun k _ => by simp [observed32, B])
    (fun j => by
      have hj := congrArg (fun v : ℕ => (v : ZMod 1009)) ((rows_facts hmatch j).2.2.2.1)
      simpa [at1128Initial,digit,B,Matrix.one_mulVec] using hj)
    (fun j => by
      change (getLast j.val : ZMod 1009) = (getState j.val / lim % B : ℕ)
      rw [← (rows_facts hmatch j).2.2.2.2]
      rw [Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0<lim)).mpr (Nat.mod_lt _ (by decide)))
    (fun i => by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
        rw [exactScaledNat_zero i j hj, zero_mul])]
      exact (rows_facts hmatch i).1)
    (by
      change (∑ j : Fin remain, getObs j.val * X j.val) = momentsPacked+1009*observerCarry
      rw [Fin.sum_univ_eq_sum_range (fun k => getObs k * X k), ← foldl_range_sum]
      exact hObs.1)
  change at1160Last = _ ∧ ∀ k<32, observed32 k =
    moments _ (fun j => (getObs j.val : ZMod 1009)) at1128Initial k
  simpa only [Nat.zero_add] using h

#print axioms next_thirty_two_actual_of_row_match
end
end RectangularH3.Krylov.G29Temporal32At1128_01L
